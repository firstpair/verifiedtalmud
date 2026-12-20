#!/usr/bin/env python3
"""Download the original-language editions listed in index/corpus.json."""
import argparse
import json
from pathlib import Path
import sys
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import urlopen

if __package__:
    from .paragraphs import load_index, require, source_path, source_sections, verify_sections
else:
    from paragraphs import load_index, require, source_path, source_sections, verify_sections

BASE = "https://storage.googleapis.com/sefaria-export/"


def download(url):
    with urlopen(url, timeout=60) as response:
        return response.read()


def fetch(folder, book, witness):
    path = source_path(witness)
    target = folder / path
    require(target.resolve().is_relative_to(folder.resolve()), f"Outside export folder: {path}")
    if target.exists():
        return source_sections(folder, book, witness)
    url = BASE + quote(path.as_posix())
    generation = witness["generation"]
    require(generation.isascii() and generation.isdecimal(), f"Invalid generation: {path}")
    try:
        data = download(url + "?generation=" + generation)
    except HTTPError as error:
        if error.code != 404:
            raise
        error.close()
        # A previous monthly export may no longer be available. The same
        # text-array digest and edition checks apply to the current object.
        data = download(url)
    sections = verify_sections(json.loads(data), book, witness, path)
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("xb") as f:
        f.write(data)
    return sections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="local directory for the Sefaria export")
    args = parser.parse_args()
    books, _ = load_index()
    total = 0
    for book in books.values():
        print(book["title"], flush=True)
        sections = {}
        for key in ["witness", "supplement"]:
            if key in book:
                part = fetch(args.folder, book, book[key])
                require(not sections.keys() & part.keys(), f"Duplicate sections in {book['title']}")
                sections.update(part)
                total += 1
        require(sections == book["sections"], f"Section counts changed: {book['title']}")
    print(f"Verified {total} source files for {len(books)} tractates.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(str(error))
