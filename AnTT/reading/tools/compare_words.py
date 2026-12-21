#!/usr/bin/env python3
"""Compare every indexed bracketed list with its original AnTT constructor expression."""
import argparse
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import re
import sys

from collection import require, safe
from lean_strings import read_quote

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts import paragraphs, translated_words

SEPARATOR = re.compile(r",\s*")


def bracketed(text):
    """Read exactly one list, keeping punctuation and word order."""
    require(text.startswith("[ ") and text.endswith(" ]"), "Expected a literal word list")
    result = []
    pos = 2
    while True:
        token, pos = read_quote(text, pos)
        result.append(token)
        if pos == len(text) - 2:
            return result
        comma = SEPARATOR.match(text, pos)
        require(comma, "Expected a comma between words")
        pos = comma.end()


def compare(group):
    relative, rows = group
    raw = ROOT / safe(relative)
    edited = ROOT / "AnTT/reading" / safe(relative.removeprefix("AnTT/") + ".in")
    before_hash, before = translated_words.definitions(raw)
    _, after = translated_words.definitions(edited)
    total = 0
    for name, symbol, line, length, checksum in rows:
        number, body = before[symbol]
        require(before_hash == checksum and number == line, f"Changed source for {name}")
        expected = translated_words.literal(body)
        _, text = after[symbol]
        values = bracketed(text)
        require(len(values) == length and expected == values, f"Words differ for {name} at {relative}:{line}")
        total += len(values)
    return len(rows), total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=4, help="number of concurrent file readers")
    args = parser.parse_args()
    if not 1 <= args.jobs <= 256:
        parser.error("Use between 1 and 256 workers")
    books, _ = paragraphs.load_index()
    positions = paragraphs.load_quotations(books)
    locations = translated_words.locations(positions)
    hashes = translated_words.file_hashes()
    groups = defaultdict(list)
    for name, _, _, _, start, stop in positions:
        path, symbol, line = locations[name]
        groups[path].append((name, symbol, line, stop - start, hashes[path]))
    count = words = 0
    with ProcessPoolExecutor(args.jobs) as pool:
        for n, size in pool.map(compare, sorted(groups.items()), chunksize=32):
            count += n
            words += size
    require(count == len(positions) == 66391 and words == 1574935, "Unexpected coverage")
    print(f"{count:,} lists across {len(groups):,} files match the archive, including all {words:,} words.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError) as e:
        raise SystemExit(str(e)) from e
