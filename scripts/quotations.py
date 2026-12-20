#!/usr/bin/env python3
"""Compare original-language word lists evaluated by Lean with their source positions."""
import argparse
from html.parser import HTMLParser
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from . import paragraphs as p
else:
    import paragraphs as p


class PlainText(HTMLParser):
    """Keep the text of a paragraph, dropping markup, notes and page markers."""
    void = set("area base br col embed hr img input link meta param source track wbr".split())

    def __init__(self):
        super().__init__()
        self.skip = 0
        self.out = []

    def handle_starttag(self, tag, attrs):
        if tag in self.void:
            if tag in ("br", "hr") and not self.skip:
                self.out.append(" ")
        elif self.skip or tag == "sup" or "footnote" in dict(attrs).get("class", "").split():
            self.skip += 1

    def handle_endtag(self, tag):
        if self.skip and tag not in self.void:
            self.skip -= 1

    def handle_data(self, data):
        if not self.skip:
            self.out.append(data)


def words(text):
    parser = PlainText()
    parser.feed(text)
    parser.close()
    return "".join(parser.out).split()


def source_tokens(folder, books, positions):
    selected = {}
    for _, title, section, n, _, _ in positions:
        selected.setdefault(title, set()).add((section, n))
    result = {}
    for title, points in selected.items():
        book = books[title]
        for key in ("witness", "supplement"):
            if key not in book:
                continue
            witness = book[key]
            path = p.source_file(folder, book, witness)
            doc = p.read(path)
            sections = p.verify_sections(doc, book, witness, path)
            for section, n in points:
                if section not in sections:
                    continue
                if book["tradition"] == "Bavli":
                    part = doc["text"][p.side_number(section)]
                else:
                    chapter, halakhah = map(int, section.split(":"))
                    part = doc["text"][chapter - 1][halakhah - 1]
                ref = (title, section, n)
                p.require(ref not in result and n <= len(part), f"Bad paragraph: {ref}")
                result[ref] = words(part[n - 1])
    output = []
    for name, title, section, n, start, stop in positions:
        paragraph = result.get((title, section, n), [])
        p.require(0 <= start < stop <= len(paragraph), f"Missing or short source for {name}")
        output.append(paragraph[start:stop])
    return output


def query(positions):
    """Only validated constant names from the local index enter the Lean query."""
    modules = set()
    for name, *_ in positions:
        match = p.WORD_LIST.fullmatch(name)
        p.require(match, f"Invalid Lean name: {name}")
        modules.add(match[1])
    lines = ["import Lean"] + [f"import VerifiedTalmud.{m}" for m in sorted(modules)]
    lines.extend(f"#eval IO.println (Lean.toJson {name}).compress" for name, *_ in positions)
    return "\n".join(lines) + "\n"


def evaluate(positions):
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=p.ROOT, input=query(positions),
        encoding="utf-8", stdout=subprocess.PIPE,
    )
    if result.returncode:
        sys.stderr.write(result.stdout[-4000:])
        raise SystemExit(result.returncode)
    return (json.loads(line) for line in result.stdout.splitlines())


def compare(positions, expected, compiled):
    for (name, title, section, n, start, stop), text, actual in zip(
            positions, expected, compiled, strict=True):
        p.require(actual == text,
                  f"{name} differs from {title} {section}:{n} at offsets [{start}, {stop})")


def count(n, noun):
    return f"{n:,} {noun}" + ("" if n == 1 else "s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, help="Sefaria export from scripts/fetch_sources.py")
    parser.add_argument("--module", help="check one module, e.g. TheTwoYohanansAtBetSherai")
    parser.add_argument("--positions-only", action="store_true",
                        help="check the texts and bounds without running Lean")
    args = parser.parse_args()
    books, _ = p.load_index()
    positions = p.load_quotations(books)
    if args.module:
        positions = [r for r in positions if r[0].split(".")[1] == args.module]
        p.require(positions, f"No indexed word lists for {args.module}")
    expected = source_tokens(args.folder, books, positions)
    stats = p.quotation_stats(positions)
    print(f"Located {count(stats['wordLists'], 'word list')} in "
          f"{count(stats['distinctParagraphs'], 'paragraph')} "
          f"from {count(stats['modules'], 'module')}.", flush=True)
    if args.positions_only:
        print("Positions only. No Lean values checked.")
        return
    compare(positions, expected, evaluate(positions))
    if stats["wordLists"] == 1:
        print("The compiled word list matches the source text.")
    else:
        print(f"All {stats['wordLists']:,} compiled word lists match the source text.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(str(error))
