"""Join a checked Lean export to exact, batch-pinned AnTT declarations.

The short AnTT symbols are local to modules. Never infer a symbol from a Lean
name, use a substring match, or assume two exports share a row order.
"""
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import islice
import json
import re

if __package__:
    from .paragraphs import ROOT, read, require
else:
    from paragraphs import ROOT, read, require

CHUNK = 256
HEADER = re.compile(r"^pub (\S+)\s*:")
VERDICT = re.compile(r"PASSED: (\d+) of \1 declarations; each kernel checked (\d+) items")


def declarations(text):
    """Parse just the generated top-level layout, preserving the source verbatim."""
    found = {}
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if match := HEADER.match(line):
            symbol = match[1]
            require(symbol not in found, f"Repeated AnTT declaration: {symbol}")
            end, body = i + 1, None
            while end < len(lines) and lines[end]:
                part = lines[end]
                if part.startswith(symbol + " "):
                    require(body is None, f"Multiple equation headers: {symbol}")
                    body = end
                else:
                    require(part.startswith((" ", "unfolding ")), f"Unexpected line after {symbol}")
                end += 1
            # Modules may contain public declarations outside the register.
            if body is not None:
                found[symbol] = (i + 1, body + 1, "\n".join(lines[i:end]))
    return found


def pairs(rows, root=ROOT):
    base = root / "AnTT"
    index = read(base / "theorems.json")
    summary = read(base / "summary.json")
    require(len(rows) == len(index) == summary["verified"] and
            {r["theorem"] for r in rows} == index.keys(), "Lean and AnTT target sets differ")
    require(Counter(row[3] for row in index.values()) == summary["axioms"], "Axiom counts differ")
    digests = {}
    items = {}
    seen = set()
    for path in (base / "batches").glob("*.json"):
        manifest = read(path)
        verdict = VERDICT.fullmatch(manifest["verdict"])
        require(verdict and int(verdict[2]) > 0, f"Unverified batch: {path.stem}")
        items[path.stem] = int(verdict[2])
        for name in manifest["targets"]:
            batch, location, _, _ = index[name]
            require(name not in seen and batch == path.stem and
                    re.fullmatch(r"sources/src/VerifiedTalmud/\w+\.antt", location),
                    f"Bad target location: {name}")
            seen.add(name)
            source, digest = manifest["files"][location.removeprefix("sources/")]
            require(source == location and digests.setdefault(location, digest) == digest,
                    f"Wrong batch source: {name}")
    require(seen == index.keys() and len(items) == summary["batches"], "Incomplete batch set")

    @lru_cache(maxsize=8)
    def module(location):
        data = (base / location).read_bytes()
        require(sha256(data).hexdigest() == digests[location], f"Changed AnTT file: {location}")
        return declarations(data.decode("utf-8"))

    for row in rows:
        name = row["theorem"]
        batch, location, symbol, report = index[name]
        require(location == "sources/src/" + row["module"].replace(".", "/") + ".antt",
                f"Wrong module: {name}")
        decls = module(location)
        require(symbol in decls, f"Missing AnTT equation: {name}")
        line, body, code = decls[symbol]
        axioms = [] if report == "none" else json.loads("[" + report + "]")
        yield dict(theorem=name, symbol=symbol, file="AnTT/" + location, line=line,
                   equation=body, batch=batch, items=items[batch], axioms=axioms, code=code)


def blocks(records):
    """Small groups keyed by full Lean name prevent positional mix-ups."""
    it = iter(records)
    while group := list(islice(it, CHUNK)):
        block = {item["theorem"]: item for item in group}
        require(len(block) == len(group), "Duplicate proof in block")
        data = json.dumps(block, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        yield gzip.compress(data, compresslevel=6, mtime=0)
