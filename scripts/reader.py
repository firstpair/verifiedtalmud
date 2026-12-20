#!/usr/bin/env python3
"""Build the self-contained name, passage and proof browser. No network access."""
import argparse
from base64 import b64encode
import gzip
import json
from pathlib import Path
import re
import sys

if __package__:
    from .paragraphs import INDEX, load_index, load_quotations, load_rows, read, require, resolve, tally
else:
    from paragraphs import INDEX, load_index, load_quotations, load_rows, read, require, resolve, tally

CHUNK = 256
MARKER = "<!-- INSERT INDEX -->"


def payload(key, obj):
    data = json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    encoded = b64encode(gzip.compress(data, mtime=0, compresslevel=9)).decode("ascii")
    return f'<script id="{key}" type="application/octet-stream">{encoded}</script>\n'


def pack(books, people, rows, report, revision, positions=()):
    require(re.fullmatch(r"v\d+\.\d+\.\d+|[0-9a-f]{40}", revision), "Use a tag or commit ID")
    ids = {key: i for i, key in enumerate(people)}
    titles = {t: i for i, t in enumerate(books)}
    sources = []
    source_ids = {}
    results = []
    for r in rows:
        ref = r["source"]
        if ref not in source_ids:
            if ref.startswith("Mishnah "):
                book, spans = -1, []
            else:
                title, spans = resolve(books, ref)
                book = titles[title]
            require(re.fullmatch(r"https://(?:www\.)?sefaria\.org/[\w.,-]+", r["url"]),
                    f"Check source URL: {ref}")
            source_ids[ref] = len(sources)
            sources.append([ref, r["url"], book, spans])
        sid = source_ids[ref]
        require(sources[sid][1] == r["url"], f"Inconsistent URLs: {ref}")
        # A theorem can use two distinct constants for one name.
        direct = sorted({ids[s] for s in r["direct"]})
        related = sorted({ids[s] for s in r["people"]} - set(direct))
        results.append([r["title"], sid, direct, related, r["theorem"],
                        r["module"].split(".")[-1], r["line"]])
    # Positions describe word lists in a module. A theorem can use only a
    # subset of them. The source reference of the theorem remains separate.
    quotations = [[name, titles[title], section, n, start, stop]
                  for name, title, section, n, start, stop in positions]
    yield payload("catalog", dict(quotations=quotations, books=list(books.values()), names=list(people.values()),
                                  sources=sources, results=results, report=report,
                                  revision=revision, chunk=CHUNK))
    # Opening a theorem decompresses just one small group, even offline.
    for start in range(0, len(rows), CHUNK):
        yield payload(f"part{start // CHUNK}",
                      [[r["note"], r["type"], r["proof"]] for r in rows[start:start + CHUNK]])


def write(file, blocks):
    template = (INDEX / "reader.html").read_text(encoding="utf-8")
    require(template.count(MARKER) == 1, "Missing index placeholder")
    before, after = template.split(MARKER)
    with file.open("x", encoding="utf-8", newline="\n") as f:
        f.write(before)
        for block in blocks:
            f.write(block)
        f.write(after)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("register", type=Path, help="JSON or gzip JSON from scripts/export.py")
    parser.add_argument("output", type=Path, help="new HTML file")
    parser.add_argument("--revision", required=True, help="GitHub source tag or full commit ID")
    args = parser.parse_args()
    books, names = load_index()
    rows = load_rows(args.register, names)
    positions = load_quotations(books)
    report = tally(books, names, rows, positions)
    require(report == read(INDEX / "summary.json"), "Report does not match this edition")
    blocks = pack(books, names, rows, report, args.revision, positions)
    write(args.output, blocks)
    print(f"Packed {len(rows):,} statements and {len(names):,} names in {args.output}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(str(error))
