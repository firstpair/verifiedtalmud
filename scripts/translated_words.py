"""Check the literal strings emitted by the Lean-to-AnTT translator.

This is a decoder for a small, closed fragment of the generated syntax.
It has no type checker, import resolution, or general evaluator. A new
encoding must be reviewed explicitly. The kernels check the actual code.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import paragraphs as p
    from . import quotations
else:
    import paragraphs as p
    import quotations

HEADER = re.compile(r"^abbrev pub (\S+) : List \{0\} String\n\1 =\s*", re.M)
LET = re.compile(r"let (s\d+)(?: : (?:Char|String|s\d+|List \{0\} (?:Char|String|ℕ)))? = (.*)", re.S)
TOKEN = re.compile(r"[()]|[^()\s]+")
CONS = object()
CHAR_LIST_TYPE = object()
STRING = object()
CHAR = object()


class CodePoint(int):
    """Distinguish characters from bare numerals."""


def decode(body, records=None):
    """Decode the local bindings before processing strings or the reviewed rows."""
    env = {"List-cons-con": CONS, "List-nil-con": (), "Char-of_nat": CHAR, "String-of_list": STRING}

    def evaluate(expr):
        tokens = TOKEN.findall(expr)
        stack = [[]]
        for token in tokens:
            if token == "(":
                stack.append([])
            elif token == ")":
                if len(stack) < 2:
                    raise ValueError("Unbalanced AnTT expression")
                value = apply(stack.pop())
                stack[-1].append(value)
            elif token in env:
                stack[-1].append(env[token])
            elif token.isascii() and token.isdecimal():
                stack[-1].append(int(token))
            else:
                raise ValueError(f"Unknown AnTT token {token}")
        if len(stack) != 1:
            raise ValueError("Unclosed AnTT expression")
        return apply(stack[0])

    def apply(args):
        if len(args) == 1:
            return args[0]
        if len(args) == 3 and args[0] is CONS and isinstance(args[2], tuple):
            return (args[1],) + args[2]
        if len(args) == 2 and args[0] is CHAR and type(args[1]) is int:
            n = args[1]
            if 0 <= n <= 0x10FFFF and not 0xD800 <= n <= 0xDFFF:
                return CodePoint(n)
        if len(args) == 2 and args[0] is STRING and isinstance(args[1], tuple):
            if all(isinstance(x, CodePoint) for x in args[1]):
                return "".join(map(chr, args[1]))
        raise ValueError(f"Unsupported AnTT application of length {len(args)}")

    *locals_, result = re.split(r"\s+in\s+", body.strip())
    for binding in locals_:
        match = LET.fullmatch(binding)
        if not match or match[1] in env:
            raise ValueError(f"Unknown binding {binding[:70]}")
        name, value = match.groups()
        if value == "List-cons {0} {α = String}":
            env[name] = CONS
        elif value == "List {0} Char":
            env[name] = CHAR_LIST_TYPE
        else:
            env[name] = evaluate(value)
    if records:
        result = records(result, evaluate, env)
    return evaluate(result)


def literal(body):
    """Decode a generated list, preserving vowels, punctuation and final letters."""
    values = decode(body)
    p.require(isinstance(values, tuple) and all(isinstance(v, str) for v in values),
              "Expected a list of strings")
    return list(values)


@lru_cache(maxsize=4)
def definitions(path):
    """Return the source digest and each literal's line and body, without its neighbors."""
    data = path.read_bytes()
    text = data.decode("utf-8")
    found = {}
    for hit in HEADER.finditer(text):
        name = hit[1]
        p.require(name not in found, f"Duplicate definition {name} in {path}")
        end = text.find("\n\n", hit.end())
        found[name] = (text.count("\n", 0, hit.start()) + 1,
                       text[hit.end():end if end >= 0 else None].rstrip())
    return sha256(data).hexdigest(), found


def locations(positions):
    """Resolve short symbols only in their indexed module and batch family."""
    index = p.read(p.INDEX / "antt-words.json")
    context = p.read(p.ROOT / "AnTT/context/manifest.json")["checks"]
    p.require(index.keys() == {row[0] for row in positions} and context.keys() <= index.keys(),
              "Unexpected AnTT word-list index")
    seen = set()
    result = {}
    for name, *_ in positions:
        symbol, line = index[name]
        prefix = "AnTT/context/" if name in context else "AnTT/sources/"
        module = name.split(".")[1]
        path = prefix + "src/VerifiedTalmud/" + module + ".antt"
        p.require(type(line) is int and line > 0 and symbol and (path, symbol) not in seen,
                  f"Invalid or repeated AnTT source for {name}")
        seen.add((path, symbol))
        result[name] = (path, symbol, line)
    return result


def file_hashes():
    base = p.ROOT / "AnTT"
    result = {}
    for manifest in [*sorted((base / "batches").glob("*.json")), base / "context/manifest.json"]:
        for path, digest in p.read(manifest)["files"].values():
            if path.startswith(("sources/", "context/")):
                key = "AnTT/" + path
                p.require(result.setdefault(key, digest) == digest, f"Digest conflict at {key}")
    return result


def compare(positions, expected):
    lookup = locations(positions)
    hashes = file_hashes()
    for (name, title, section, n, start, stop), tokens in zip(positions, expected, strict=True):
        path, symbol, line = lookup[name]
        digest, declarations = definitions(p.ROOT / path)
        p.require(digest == hashes[path] and symbol in declarations, f"Unknown declaration at {path}")
        actual, body = declarations[symbol]
        p.require(line == actual and len(tokens) == stop - start and literal(body) == tokens,
                  f"Translation differs at {path}:{line} for {name}, {title} {section}:{n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="pinned Sefaria export from scripts/fetch_sources.py")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--compiled", type=Path, help="line-delimited results of an earlier Lean quotation query")
    group.add_argument("--without-lean", action="store_true", help="compare only source texts and AnTT")
    args = parser.parse_args()
    books, _ = p.load_index()
    positions = p.load_quotations(books)
    expected = quotations.source_tokens(args.folder, books, positions)
    if not args.without_lean:
        if args.compiled:
            with args.compiled.open(encoding="utf-8") as compiled:
                quotations.compare(positions, expected, map(json.loads, compiled))
        else:
            quotations.compare(positions, expected, quotations.evaluate(positions))
        print(f"Lean matched {len(expected):,} word lists.", flush=True)
    compare(positions, expected)
    print(f"AnTT matched {len(expected):,} word lists ({sum(map(len, expected)):,} tokens).")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(str(error))
