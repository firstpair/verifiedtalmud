#!/usr/bin/env python3
"""Build the self-contained name, passage and proof browser. No network access."""
import argparse
from base64 import b64encode
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if __package__:
    from .phrases import locator
    from .translated_words import locations
    from .pairs import CHUNK, blocks, pairs
    from .paragraphs import INDEX, load_index, load_quotations, load_rows, read, require, resolve, tally
else:
    from phrases import locator
    from translated_words import locations
    from pairs import CHUNK, blocks, pairs
    from paragraphs import INDEX, load_index, load_quotations, load_rows, read, require, resolve, tally

MARKER = "<!-- INSERT INDEX -->"


def binary(key, data):
    encoded = b64encode(data).decode("ascii")
    return f'<script id="{key}" type="application/octet-stream">{encoded}</script>\n'


def payload(key, obj):
    data = json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return binary(key, gzip.compress(data, mtime=0, compresslevel=9))


def pack(books, people, rows, report, revision, positions, word_sources, locate, readings=()):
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
    quotations = []
    for name, title, section, n, start, stop in positions:
        path, _, line = word_sources[name]
        auxiliary = path.startswith("AnTT/context/")
        quotations.append([name, titles[title], section, n, start, stop, line, auxiliary])
    yield payload("catalog", dict(quotations=quotations, readings=readings, books=list(books.values()),
                                  names=list(people.values()),
                                  sources=sources, results=results, report=report,
                                  revision=revision, chunk=CHUNK))
    # Opening a theorem decompresses just one small group, even offline.
    for start in range(0, len(rows), CHUNK):
        yield payload(f"part{start // CHUNK}",
                      [[r["note"], r["type"], r["proof"], locate(r["type"])]
                       for r in rows[start:start + CHUNK]])


def write(file, blocks):
    template = (INDEX / "reader.html").read_text(encoding="utf-8")
    require(template.count(MARKER) == 1, "Missing index placeholder")
    marker = "/* INSERT READER */"
    renderer = (INDEX / "anttReading.js").read_text(encoding="utf-8")
    require(template.count(marker) == 1 and "</script" not in renderer.lower(), "Bad inline reader")
    require("export function proofNotation(" in renderer and "export function fragments(" in renderer,
            "Missing AnTT display functions")
    template = template.replace(marker, renderer.replace("export function ", "function "))
    links = (INDEX / "inputLinks.js").read_text(encoding="utf-8")
    marker = "/* INSERT LINKS */"
    require(template.count(marker) == 1 and "</script" not in links.lower()
            and "export function quotedLocation(" in links, "Bad input links")
    template = template.replace(marker, links.replace("export function ", "function ")
                                .replace("export const ", "const "))
    before, after = template.split(MARKER)
    with file.open("x", encoding="utf-8", newline="\n") as f:
        f.write(before)
        for block in blocks:
            f.write(block)
        f.write(after)


def paired(books, names, rows, report, revision, positions):
    sources = locations(positions)
    yield from pack(books, names, rows, report, revision, positions, sources, locator(positions, sources),
                    read(INDEX / "name-readings.json"))
    for i, data in enumerate(blocks(pairs(rows))):
        yield binary(f"antt{i}", data)
    # Keep the original statement and translation blocks byte-for-byte intact.
    # A separate table maps the archived lines to the quoted input edition.
    tool = INDEX.parent / "AnTT/reading/tools/map_lines.py"
    if tool.is_file():
        with TemporaryDirectory() as tmp:
            dest = Path(tmp) / "lines.json.gz"
            subprocess.run([sys.executable, "-B", str(tool), str(dest)], check=True)
            yield binary("inputLines", dest.read_bytes())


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
    write(args.output, paired(books, names, rows, report, args.revision, positions))
    print(f"Packed {len(rows):,} statements and {len(names):,} names in {args.output}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
