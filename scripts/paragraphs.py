#!/usr/bin/env python3
"""Count explicit citations in the registered statements and check the name index.

Use --register with the Lean export (.json or .json.gz) to check proof locations
and direct person links as well. The register itself is produced by export.py.
"""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

if __package__:
    from .export import statements
else:
    from export import statements

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "index"
CITATION = re.compile(
    r"(?P<title>.+) (?P<section>[1-9]\d*[ab]|[1-9]\d*:[1-9]\d*)"
    r"(?::(?P<first>[1-9]\d*)(?:[–-](?:(?P<end>[1-9]\d*[ab]):)?(?P<last>[1-9]\d*))?)?"
)
CATALOG = re.compile(r'^def «([^»]+)» : Person := ⟨"([^"]+)"⟩$', re.M)
MODULE = re.compile(r'VerifiedTalmud\.[A-Za-z0-9_]+')
FIELDS = {"direct", "type", "proof", "module", "line"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf-8") as f:
            return json.load(f)
    return json.loads(path.read_bytes())


def keyed(rows, key):
    result = {r[key]: r for r in rows}
    require(result and len(result) == len(rows), f"Empty or duplicate {key} index")
    return result


def side_number(key):
    return 2 * (int(key[:-1]) - 1) + int(key[-1] == "b")


def side_key(number):
    return f"{number // 2 + 1}{'ab'[number % 2]}"


def resolve(books, source):
    """Return (title, [(section, first, last), ...]) with inclusive bounds.

    A section without paragraph numbers yields an empty list. Cross-side
    citations must include two numbered endpoints and every intervening side.
    """
    ref = CITATION.fullmatch(source)
    require(ref and ref["title"] in books, f"Unknown Talmud source: {source}")
    title = ref["title"]
    sizes = books[title]["sections"]
    start = ref["section"]
    end = ref["end"] or start
    require(start in sizes and end in sizes, f"Missing section: {source}")
    if not ref["first"]:
        return title, []
    lo = int(ref["first"])
    hi = int(ref["last"] or lo)
    require(lo <= sizes[start] and hi <= sizes[end], f"Out of bounds: {source}")
    if start == end:
        require(lo <= hi, f"Reversed range: {source}")
        return title, [(start, lo, hi)]
    require(":" not in start and side_number(start) < side_number(end),
            f"Invalid cross-side citation: {source}")
    spans = []
    for i in range(side_number(start), side_number(end) + 1):
        key = side_key(i)
        require(key in sizes, f"Missing intermediate side: {source}")
        spans.append((key, lo if key == start else 1, hi if key == end else sizes[key]))
    return title, spans


def source_path(witness):
    path = Path(witness["path"])
    require(str(path).startswith("json/Talmud/") and ".." not in path.parts,
            f"Bad path: {path}")
    return path


def source_file(folder, book, witness):
    path = source_path(witness)
    src = folder / path
    if not src.exists():
        src = folder / f"{book['title']}--{path.name}"
    return src


def source_sections(folder, book, witness):
    """Check a local Sefaria export against the text-array digest in the index."""
    src = source_file(folder, book, witness)
    return verify_sections(read(src), book, witness, src)


def verify_sections(doc, book, witness, src):
    require((doc["title"], doc["language"], doc["versionTitle"], doc["license"]) ==
            (book["title"], "he", witness["edition"], witness["license"]),
            f"Witness mismatch: {src}")
    raw = json.dumps(doc["text"], ensure_ascii=False, separators=(",", ":")).encode()
    require(sha256(raw).hexdigest() == witness["textSha256"], f"Changed text: {src}")
    require(isinstance(doc["text"], list), f"Expected a text array: {src}")
    result = {}
    for i, item in enumerate(doc["text"]):
        require(isinstance(item, list), f"Expected an array at {src} index {i}")
        parts = ([(side_key(i), item)] if book["tradition"] == "Bavli" else
                 [(f"{i+1}:{j+1}", part) for j, part in enumerate(item)])
        for key, part in parts:
            require(isinstance(part, list), f"Expected a paragraph array: {src} {key}")
            if part and ("include" not in witness or key in witness["include"]):
                require(all(isinstance(t, str) and t.strip() for t in part),
                        f"Empty source paragraph: {src} {key}")
                result[key] = len(part)
    if "include" in witness:
        require(set(witness["include"]) == set(result), f"Missing supplement: {src}")
    return result


def load_index(sources=None):
    books = keyed(read(INDEX / "corpus.json"), "title")
    names = keyed(read(INDEX / "names.json"), "id")
    for title, book in books.items():
        tradition = book["tradition"]
        require(tradition in {"Bavli", "Yerushalmi"}, f"Unknown tradition: {title}")
        pattern = r"[1-9]\d*[ab]" if tradition == "Bavli" else r"[1-9]\d*:[1-9]\d*"
        require(book["sections"] and all(re.fullmatch(pattern, key) and
                type(n) is int and n > 0 for key, n in book["sections"].items()),
                f"Invalid section: {title}")
        if sources is not None:
            sections = source_sections(sources, book, book["witness"])
            if "supplement" in book:
                more = source_sections(sources, book, book["supplement"])
                require(not (more.keys() & sections.keys()), f"Duplicate source: {title}")
                sections.update(more)
            require(sections == book["sections"], f"Section counts changed: {title}")

    catalog = set()
    for file in ["Catalog.lean", "CatalogAdditions.lean"]:
        text = (ROOT / "VerifiedTalmud" / file).read_text(encoding="utf-8")
        entries = CATALOG.findall(text)
        require(len(entries) == len(re.findall("^def ", text, re.M)), f"Inspect {file}")
        for slug, value in entries:
            require(slug == value and slug not in catalog, f"Invalid catalog key: {slug}")
            catalog.add(slug)
    require(catalog == names.keys(), f"Catalog mismatch: {catalog ^ names.keys()}")
    for slug, person in names.items():
        require(person["en"].strip() and isinstance(person["he"], str) and
                isinstance(person["locations"], dict), f"Malformed profile: {slug}")
        aliases = person["aliases"]
        require(isinstance(aliases, list) and
                all(isinstance(a, str) and a and a.strip() == a for a in aliases) and
                len(set(aliases)) == len(aliases), f"Invalid aliases: {slug}")
        for title, keys in person["locations"].items():
            require(title in books and isinstance(keys, list) and keys and
                    len(keys) == len(set(keys)) and
                    set(keys) <= books[title]["sections"].keys(),
                    f"Invalid location for {slug} in {title}")
    return books, names


@lru_cache(maxsize=8)
def module_lines(module):
    require(MODULE.fullmatch(module), f"Invalid module: {module}")
    path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    return path.read_text(encoding="utf-8").split("\n")


def check_export(row, original):
    """Compare a Lean export with its dossier and the exact source location."""
    label = original["theorem"]
    require(row.keys() == original.keys() | FIELDS and
            all(row[k] == v for k, v in original.items()), f"Changed dossier: {label}")
    require(isinstance(row["direct"], list) and set(row["direct"]) <= set(row["people"]),
            f"Unlinked direct name: {label}")
    line = row["line"]
    proof = row["proof"]
    require(type(line) is int and line > 0 and proof.strip() and row["type"].strip(),
            f"Missing declaration: {label}")
    lines = module_lines(row["module"])
    excerpt = "\n".join(lines[line - 1:line + proof.count("\n")])
    # These registered declarations span whole lines. Require the full text at
    # that position, including any doc comment emitted by the Lean exporter.
    require(proof == excerpt, f"Proof text differs at {row['module']}:{line} ({label})")
    header = re.search(r"^theorem\s+([^\s(:{\[]+)", proof, re.M)
    require(header and header[1] == label.rsplit(".", 1)[-1],
            f"Wrong declaration at {row['module']}:{line} ({label})")


def load_rows(register, names):
    rows = read(register) if register else []
    size = 0
    for i, original in enumerate(statements()):
        require(FIELDS.isdisjoint(original), f"Export-only field in dossier: {original['theorem']}")
        require(set(original["people"]) <= names.keys(), f"Unknown name: {original['theorem']}")
        if register:
            require(i < len(rows), "Incomplete Lean export")
            check_export(rows[i], original)
        else:
            rows.append(original)
        size += 1
    require(len(rows) == size > 0, "Empty register or extra statements in Lean export")
    return rows


def paragraphs(spans):
    for section, first, last in spans:
        for number in range(first, last + 1):
            yield section, number


WORD_LIST = re.compile(r"Talmud\.([A-Za-z_][A-Za-z_0-9]*)\.([A-Za-z_][A-Za-z_0-9]*)")


def load_quotations(books):
    """Load source positions independently of a theorem's citation range."""
    positions = read(INDEX / "quotations.json")
    require(isinstance(positions, list) and positions, "Empty quotation index")
    seen = set()
    modules = set()
    for ident, title, section, n, start, stop in positions:
        ref = WORD_LIST.fullmatch(ident)
        require(ref and ident not in seen, f"Bad or duplicate word list: {ident}")
        seen.add(ident)
        modules.add(ref[1])
        require(title in books and section in books[title]["sections"] and
                all(type(i) is int for i in (n, start, stop)) and
                0 < n <= books[title]["sections"][section] and 0 <= start < stop,
                f"Invalid quotation position: {ident}")
    for module in modules:
        require((ROOT / "VerifiedTalmud" / f"{module}.lean").is_file(),
                f"Missing module for quotation: {module}")
    return positions


def quotation_stats(positions):
    return dict(wordLists=len(positions),
                modules=len({p[0].split(".")[1] for p in positions}),
                distinctParagraphs=len({(p[1], p[2], p[3]) for p in positions}),
                tokens=sum(stop - start for *_, start, stop in positions))


def tally(books, names, rows, positions=()):
    """Count a paragraph once regardless of how many results refer to it."""
    cited = {t: set() for t in books}
    singles = {t: set() for t in books}
    per_book = Counter()
    sources = {}
    mishnah = Counter()
    editorial = set()
    direct = set()
    broad = set()
    named = 0
    for row in rows:
        editorial.update(row["people"])
        # A person can occur via more than one Lean constant in the same type.
        direct.update(row.get("direct", []))
        named += bool(row.get("direct"))
        source = row["source"]
        if source.startswith("Mishnah "):
            mishnah[source] += 1
            continue
        if source not in sources:
            title, spans = sources[source] = resolve(books, source)
            if not spans:
                broad.add(source)
            points = list(paragraphs(spans))
            cited[title].update(points)
            if len(points) == 1:
                singles[title].update(points)
        per_book[sources[source][0]] += 1

    details = []
    for title, book in books.items():
        total = sum(book["sections"].values())
        if len(cited[title]) != total:
            missing = [f"{key}:{k}" for key, count in book["sections"].items()
                       for k in range(1, count + 1) if (key, k) not in cited[title]]
            raise ValueError(f"{title}: {len(missing)} uncited, including {missing[:8]}")
        details.append(dict(title=title, tradition=book["tradition"],
                            sections=len(book["sections"]), paragraphs=total,
                            explicitlyCited=len(cited[title]), individuallyCited=len(singles[title]),
                            citedOnlyInRanges=total-len(singles[title]), statements=per_book[title]))

    def totals(selection):
        fields = ("sections", "paragraphs", "explicitlyCited", "individuallyCited",
                  "citedOnlyInRanges", "statements")
        return {"tractates": len(selection),
                **{key: sum(row[key] for row in selection) for key in fields}}

    results = {
        "statements": len(rows),
        "quotations": quotation_stats(positions),
        "talmud": totals(details),
        "traditions": {k: totals([r for r in details if r["tradition"] == k])
                       for k in ("Bavli", "Yerushalmi")},
        "distinctTalmudCitations": len(sources),
        "unnumberedCitations": sorted(broad),
        "standaloneMishnah": {"statements": sum(mishnah.values()), "distinctCitations": len(mishnah)},
        "names": {
            "profiles": len(names),
            "aliases": sum(len(p["aliases"]) for p in names.values()),
            "withLocations": sum(bool(p["locations"]) for p in names.values()),
            "sectionLinks": sum(len(v) for p in names.values() for v in p["locations"].values()),
            "linkedToStatements": len(editorial),
        },
        "books": details,
    }
    if "direct" in rows[0]:
        results["names"].update(direct=len(direct), editorialOnly=len(editorial - direct),
                                statementsWithDirectNames=named)
        results["modulesWithStatements"] = len({r["module"] for r in rows})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--register", type=Path, help="JSON or gzip JSON from scripts/export.py")
    parser.add_argument("--sources", type=Path, help="also check local Sefaria export arrays")
    parser.add_argument("--check", action="store_true", help="compare totals to index/summary.json")
    parser.add_argument("--json", action="store_true", help="print a full JSON report")
    args = parser.parse_args()
    books, names = load_index(args.sources)
    rows = load_rows(args.register, names)
    report = tally(books, names, rows, load_quotations(books))
    if args.check:
        expected = read(INDEX / "summary.json")
        if not args.register:
            expected.pop("modulesWithStatements")
            for key in ("direct", "editorialOnly", "statementsWithDirectNames"):
                expected["names"].pop(key)
        require(report == expected, "Totals differ from index/summary.json")
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    print(f"{len(rows):,} statements and {len(names):,} name profiles")
    print(f"{report['quotations']['wordLists']:,} word list positions (see scripts/quotations.py for text checks)")
    for tradition, counts in report["traditions"].items():
        print(f"{tradition}: {counts['explicitlyCited']:,}/{counts['paragraphs']:,} paragraphs "
              f"({counts['citedOnlyInRanges']:,} only in ranges)")
    if args.register:
        print(f"{report['names']['direct']:,} names in theorem types (from the supplied export)")
    else:
        print("Dossiers only. Supply --register to check exported proofs and direct names.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        sys.exit(str(error))
