"""Compare generated Lean-export terms before and after quoting.

This check is specific to the generated exports. It compares corresponding
clauses after expanding closed scalar, string and word-list abbreviations.
Imports have their own layout and are checked by the project digest. This is
an extra consistency test, independent of the bridge and the two kernels.
"""
import re

LEX = re.compile(r'"(?:[^"\\\n]|\\.)*"|s[0-9]+(?=\.)|[()[\]{}⦃⦄;,]|[^()\s\[\]{}⦃⦄;,"]+')
HEAD = re.compile(r"(?m)(?=^\S)")
ESC = re.compile(r"\\(?:u\{[0-9a-fA-F]{1,6}\}|x[0-9A-Fa-f]{2}|.)")
SLOT = re.compile(r"s[0-9]+")
NIL = "List-nil-con"
CONS = "List-cons-con"
OF = "String-of_list"
C = "Char-of_nat"
TY = ["List", "{", "0", "}", "Char"]
WORD_CONS = ["List-cons", "{", "0", "}", "{", "α", "=", "String", "}"]


def escape(m):
    s = m[0]
    if s[1] in "xu":
        return chr(int(s[3:-1] if s[1] == "u" else s[2:], 16))
    return {"n": "\n", "r": "\r", "t": "\t", "'": "'", '"': '"', "\\": "\\", "0": "\0"}[s[1]]


def literal(s):
    body = s[1:-1]
    return ESC.sub(escape, body) if "\\" in body else body


def letters(ts, i, env):
    """Read an archived closed list of characters, ignoring any line breaks."""
    out = []
    nested = 0
    while True:
        if ts[i] == NIL:
            i += 1
            break
        alias = env.get(ts[i])
        if alias and alias[0] == "chars":
            out.append(alias[1])
            i += 1
            break
        if ts[i] == "(":
            i += 1
            nested += 1
        if ts[i] != CONS:
            return
        i += 1
        if ts[i] == "(" and ts[i + 1] == C and ts[i + 2].isdecimal() and ts[i + 3] == ")":
            out.append(chr(int(ts[i + 2])))
            i += 4
        else:
            c = env.get(ts[i])
            if not c or c[0] != "char":
                return
            out.append(c[1])
            i += 1
    for _ in range(nested):
        if ts[i] != ")":
            return
        i += 1
    return "".join(out), i


def word(ts, i, env):
    if ts[i].startswith('"'):
        return literal(ts[i]), i + 1
    v = env.get(ts[i])
    if v and v[0] == "word":
        return v[1], i + 1
    if ts[i] == "(" and ts[i + 1] == OF:
        x = letters(ts, i + 2, env)
        if x and ts[x[1]] == ")":
            return x[0], x[1] + 1
    if ts[i] == OF:
        return letters(ts, i + 1, env)


def words(ts, i, env):
    """A closed word list, or a sequence of words prepended to a variable."""
    out = []
    if ts[i] == "[" and ts[i + 1].startswith('"'):
        i += 1
        while True:
            if not ts[i].startswith('"'):
                return
            out.append(literal(ts[i]))
            if ts[i + 1] == "]":
                return ("words", out, NIL), i + 2
            if ts[i + 1] != ",":
                return
            i += 2
    if ts[i].startswith('"') and ts[i + 1] == "∷":
        while ts[i].startswith('"') and ts[i + 1] == "∷":
            out.append(literal(ts[i]))
            i += 2
        if SLOT.fullmatch(ts[i]):
            return ("words", out, ts[i]), i + 1
        return
    depth = 0
    while ts[i] == CONS or env.get(ts[i]) == ("cons",):
        w = word(ts, i + 1, env)
        if not w:
            return
        s, i = w
        out.append(s)
        if ts[i] == NIL or SLOT.fullmatch(ts[i]):
            tail = ts[i]
            i += 1
            for _ in range(depth):
                if ts[i] != ")":
                    return
                i += 1
            return ("words", out, tail), i
        if ts[i] != "(":
            return
        i += 1
        depth += 1


def value(ts, i, env):
    t = ts[i]
    if t in (CONS, "[") or t.startswith('"') or env.get(t) == ("cons",):
        if group := words(ts, i, env):
            return group
    if t == OF or t.startswith('"'):
        if w := word(ts, i, env):
            return ("word", w[0]), w[1]
    if t == CONS:
        if chars := letters(ts, i, env):
            return ("chars", chars[0]), chars[1]
    if t == C and ts[i + 1].isdecimal():
        return ("char", chr(int(ts[i + 1]))), i + 2
    if t in ("charList", "charLit") and ts[i + 1].startswith('"'):
        s = literal(ts[i + 1])
        if t == "charLit" and len(s) != 1:
            raise ValueError("Not a single scalar")
        return ("chars" if t == "charList" else "char", s), i + 2
    if t == "List" and ts[i:i + len(TY)] == TY:
        return ("type",), i + len(TY)
    if t == "List-cons" and ts[i:i + len(WORD_CONS)] == WORD_CONS:
        return ("cons",), i + len(WORD_CONS)
    if t in env:
        return env[t], i + 1


def binding(ts, i, env):
    if not SLOT.fullmatch(ts[i + 1]):
        return
    j = i + 2
    typed = ts[j] == ":"
    if typed:
        if ts[j + 1:j + 6] == TY:
            j += 6
        elif ts[j + 1] in ("String", "Char") or env.get(ts[j + 1]) == ("type",):
            j += 2
        else:
            return
    if ts[j] != "=":
        return
    v = value(ts, j + 1, env)
    if v and v[0][0] != "words" and ts[v[1]] == "in":
        return v[0], v[1] + 1


def normal(code):
    """Tokenise one generated clause. Each group restores the aliases it shadows."""
    ts = LEX.findall(code)
    end = len(ts)
    ts.extend([""] * 12)
    i = 0
    out, saved, env, scopes = [], {}, {}, []
    while i < end:
        t = ts[i]
        if i > 0 and ts[i - 1] == "let":
            # A binder declares this name. Only its right hand side sees an outer value.
            out.append(t)
            i += 1
            continue
        if t == "let" and (local := binding(ts, i, env)):
            name = ts[i + 1]
            saved.setdefault(name, env.get(name))
            env[name], i = local
            continue
        if t == "λ" and ts[i + 1] not in ("(", "{", "⦃"):
            # In an untyped lambda the parameter list ends with a dot.
            j = i + 1
            while j < end and (ts[j] == "." or re.fullmatch(r"[\w'-]+\.?", ts[j])):
                if ts[j] in env:
                    saved.setdefault(ts[j], env.pop(ts[j]))
                if ts[j].endswith("."):
                    break
                j += 1
        if t in ("let", "(", "{", "⦃", "["):
            if t in ("(", "{", "⦃") and ts[i + 1] in env and ts[i + 2] == ":":
                # A dependent parameter shadows the name in the enclosing body.
                name = ts[i + 1]
                saved.setdefault(name, env.pop(name))
            if t == "[" and (group := words(ts, i, env)):
                v, i = group
                out.append(v)
                continue
            intro = ts[i + 1] if t == "let" else None
            scopes.append((saved, intro))
            saved = {}
        elif t in ("in", ")", "}", "⦄", "]", ";", "|"):
            for name, old in saved.items():
                if old is None:
                    env.pop(name, None)
                else:
                    env[name] = old
            if t in (";", "|"):
                saved = {}
            elif scopes:
                saved, intro = scopes.pop()
                if intro in env:
                    saved.setdefault(intro, env[intro])
                    del env[intro]
            if t == ")" and len(out) > 1 and out[-2] == "(" and isinstance(out[-1], tuple):
                out[-2:] = [out[-1]]
                i += 1
                continue
        elif (item := value(ts, i, env)):
            v, i = item
            out.append(v)
            continue
        out.append(t)
        i += 1
    return out


def expression_units(src):
    for unit in HEAD.split(src):
        if unit.strip() and not unit.startswith(("from ", "open ", "import ")):
            yield unit


def compare(archived, edit, location):
    """Compare all changed bodies and signatures. Return the number compared."""
    changed = 0
    for n, (a, b) in enumerate(zip(expression_units(archived), expression_units(edit), strict=True), 1):
        if a == b:
            continue
        changed += 1
        old, new = normal(a), normal(b)
        if old != new:
            i = next((i for i, (x, y) in enumerate(zip(old, new)) if x != y), min(len(old), len(new)))
            raise ValueError(f"Changed term at {location}, clause {n}, token {i + 1}")
    return changed
