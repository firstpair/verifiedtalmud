"""Locate literal take/drop clauses in theorem types without guessing by substring.

The quotation index covers leaves. Some types instead refer to concatenations
of those leaves, selected portions or aliases in other modules. Resolve only
the closed set of list expressions used here. Check each resulting slice
against the actual strings in the corresponding AnTT definitions.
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
    from . import translated_words as words
else:
    import paragraphs as p
    import translated_words as words

STRING = r'"(?:\\.|[^"\\])*"'
CLAUSE = re.compile(r'List\.take\s+(\d+)\s+\(List\.drop\s+(\d+)\s+(Talmud\.\w+\.\w+)\)'
                    rf'\s*=\s*(\[\s*{STRING}(?:\s*,\s*{STRING})*\s*\])')
REF = r'(?:Talmud\.\w+\.)?\w+'
SELECTION = re.compile(rf'(?:\(({REF})\.drop (\d+)\)\.take (\d+)|({REF})\.(drop|take) (\d+))')
FIRST_INDEX = re.compile(rf'({REF})\.drop \(\1\.idxOf ({STRING})\)')
# This model strips conjunctions and groups multiple source words into a
# single relationship. Its literal list is not a verbatim quotation.
NORMALIZED = "Talmud.FifteenRelationshipsAcrossTwoPages.firstNine"


def portion(pieces, skip, size):
    """Slice a concatenation of (quotation index, paragraph start, stop) triples."""
    result = []
    for i, a, b in pieces:
        if skip >= b - a:
            skip -= b - a
            continue
        left = a + skip
        right = min(b, left + size)
        if left < right:
            result.append((i, left, right))
            size -= right - left
        if not size:
            break
        skip = 0
    return result


def locator(positions, locations):
    """Return a function mapping each theorem type to [literal, source intervals] pairs."""
    leaves = {name: [(i, a, b)] for i, (name, _, _, _, a, b) in enumerate(positions)}
    hashes = words.file_hashes()
    inputs = p.read(p.ROOT / "AnTT/inputs.json")

    @lru_cache(maxsize=32)
    def tokens(i):
        name, _, _, _, a, b = positions[i]
        path, symbol, line = locations[name]
        digest, defs = words.definitions(p.ROOT / path)
        p.require(hashes[path] == digest and defs[symbol][0] == line, name)
        result = words.literal(defs[symbol][1])
        p.require(len(result) == b - a, name)
        return result

    def content(pieces):
        result = []
        for i, start, stop in pieces:
            base = positions[i][4]
            result.extend(tokens(i)[start-base:stop-base])
        return result

    @lru_cache(maxsize=32)
    def resolve(name, path=()):
        if name in leaves:
            return leaves[name]
        p.require(name not in path, f"Cyclic list alias {name}")
        prefix, module, local = name.split(".")
        filename = f"VerifiedTalmud/{module}.lean"
        source = (p.ROOT / filename).read_bytes()
        p.require(sha256(source).hexdigest() == inputs[filename], f"Changed source {filename}")
        definitions = re.findall(rf"^(?:abbrev|def) {re.escape(local)}(?: : List String)? := (.+)$",
                                 source.decode("utf-8"), re.M)
        p.require(len(definitions) == 1, f"Unknown definition {name}")
        expr = definitions[0]

        def dereference(key):
            label = key if key.startswith("Talmud.") else f"{prefix}.{module}.{key}"
            return resolve(label, path + (name,))

        if re.fullmatch(rf"{REF}(?: \+\+ {REF})*", expr):
            return [piece for key in expr.split(" ++ ") for piece in dereference(key)]
        if m := SELECTION.fullmatch(expr):
            pieces = dereference(m[1] or m[4])
            skip = int(m[2] or (m[6] if m[5] == "drop" else 0))
            size = int(m[3] or (m[6] if m[5] == "take" else sum(b - a for _, a, b in pieces)))
            return portion(pieces, skip, size)
        if m := FIRST_INDEX.fullmatch(expr):
            pieces = dereference(m[1])
            source_words = content(pieces)
            return portion(pieces, source_words.index(json.loads(m[2])), len(source_words))
        raise ValueError(f"Unsupported quotation expression for {name}")

    def locate(statement):
        result = []
        for size, skip, name, raw in CLAUSE.findall(statement):
            if not re.search("[א-ת]", raw) or name == NORMALIZED:
                continue
            literal = json.loads(raw)
            pieces = portion(resolve(name), int(skip), int(size))
            p.require(len(literal) == int(size) and content(pieces) == literal,
                      f"Wrong word sequence at {name} offset {skip}")
            result.append([" ".join(literal), pieces])
        return result

    return locate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("register", type=Path)
    args = parser.parse_args()
    books, names = p.load_index()
    positions = p.load_quotations(books)
    locate = locator(positions, words.locations(positions))
    count = rows = split = 0
    for row in p.load_rows(args.register, names):
        phrases = locate(row["type"])
        count += len(phrases)
        rows += bool(phrases)
        split += sum(len(parts) > 1 for _, parts in phrases)
    print(f"Located {count:,} literal phrases in {rows:,} theorem types. "
          f"{split:,} crossed a word-list boundary.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError, TypeError) as error:
        sys.exit(str(error))
