#!/usr/bin/env python3
"""Create a portable SQLite concordance from a checked Lean export."""
import argparse
from contextlib import closing
import json
import sqlite3
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil

if __package__:
    from .phrases import locator
    from .translated_words import locations
    from .pairs import pairs
    from .paragraphs import INDEX, load_index, load_quotations, load_rows, paragraphs, read, require, resolve, tally
else:
    from phrases import locator
    from translated_words import locations
    from pairs import pairs
    from paragraphs import INDEX, load_index, load_quotations, load_rows, paragraphs, read, require, resolve, tally

SCHEMA = """
PRAGMA foreign_keys = ON;
PRAGMA user_version = 2;
CREATE TABLE tractate (
  title TEXT PRIMARY KEY, hebrew TEXT NOT NULL, tradition TEXT NOT NULL
);
CREATE TABLE section (
  book TEXT NOT NULL REFERENCES tractate, label TEXT NOT NULL,
  ordinal INTEGER NOT NULL, length INTEGER NOT NULL CHECK (length>0),
  PRIMARY KEY (book,label)
) WITHOUT ROWID;
CREATE TABLE paragraph (
  id INTEGER PRIMARY KEY,
  book TEXT NOT NULL, section TEXT NOT NULL, number INTEGER NOT NULL,
  UNIQUE (book,section,number),
  FOREIGN KEY (book,section) REFERENCES section (book,label)
);
CREATE TABLE person (
  slug TEXT PRIMARY KEY, english TEXT NOT NULL, hebrew TEXT, era TEXT NOT NULL,
  category TEXT NOT NULL, identity_note TEXT, passage TEXT, work TEXT,
  collective TEXT, supplied TEXT
);
CREATE TABLE alias (
  slug TEXT NOT NULL REFERENCES person, ordinal INTEGER NOT NULL,
  spelling TEXT NOT NULL, PRIMARY KEY (slug,ordinal)
) WITHOUT ROWID;
CREATE TABLE location (
  slug TEXT NOT NULL REFERENCES person, book TEXT NOT NULL, section TEXT NOT NULL,
  PRIMARY KEY (slug,book,section),
  FOREIGN KEY (book,section) REFERENCES section (book,label)
) WITHOUT ROWID;
CREATE TABLE citation (
  id INTEGER PRIMARY KEY, source TEXT NOT NULL UNIQUE, url TEXT NOT NULL,
  kind TEXT NOT NULL CHECK(kind IN ('numbered','section','mishnah')),
  paragraph_count INTEGER NOT NULL CHECK(paragraph_count>=0)
);
CREATE TABLE cites (
  citation_id INTEGER NOT NULL REFERENCES citation,
  paragraph_id INTEGER NOT NULL REFERENCES paragraph,
  PRIMARY KEY (citation_id,paragraph_id)
) WITHOUT ROWID;
CREATE TABLE name_reading (
  paragraph_id INTEGER NOT NULL REFERENCES paragraph, occurrence INTEGER NOT NULL,
  pointed_offset INTEGER NOT NULL, venice_offset INTEGER NOT NULL, english_offset INTEGER NOT NULL,
  pointed TEXT NOT NULL, venice TEXT NOT NULL, english TEXT NOT NULL,
  pointed_name TEXT NOT NULL, venice_name TEXT NOT NULL, english_name TEXT NOT NULL,
  lean_line INTEGER NOT NULL, PRIMARY KEY (paragraph_id, occurrence)
) WITHOUT ROWID;
CREATE TABLE quotation (
  declaration TEXT PRIMARY KEY, module TEXT NOT NULL,
  paragraph_id INTEGER NOT NULL REFERENCES paragraph,
  start_token INTEGER NOT NULL CHECK(start_token>=0),
  stop_token INTEGER NOT NULL CHECK(stop_token>start_token),
  antt_file TEXT NOT NULL, antt_symbol TEXT NOT NULL, antt_line INTEGER NOT NULL CHECK(antt_line>0),
  UNIQUE (antt_file, antt_symbol)
) WITHOUT ROWID;
CREATE TABLE theorem (
  id INTEGER PRIMARY KEY, name TEXT NOT NULL UNIQUE,
  citation_id INTEGER NOT NULL REFERENCES citation, title TEXT NOT NULL,
  note TEXT NOT NULL, module TEXT NOT NULL, line INTEGER NOT NULL,
  statement TEXT NOT NULL, proof TEXT NOT NULL
);
CREATE TABLE antt (
  theorem_id INTEGER PRIMARY KEY REFERENCES theorem,
  file TEXT NOT NULL, symbol TEXT NOT NULL,
  line INTEGER NOT NULL CHECK(line>0), equation INTEGER NOT NULL CHECK(equation>line),
  batch TEXT NOT NULL, items_per_kernel INTEGER NOT NULL CHECK(items_per_kernel>0),
  axioms TEXT NOT NULL, proof TEXT NOT NULL,
  UNIQUE(file,symbol), UNIQUE(file,line)
);
CREATE TABLE phrase (
  theorem_id INTEGER NOT NULL REFERENCES theorem, ordinal INTEGER NOT NULL,
  text TEXT NOT NULL, PRIMARY KEY (theorem_id, ordinal)
) WITHOUT ROWID;
CREATE TABLE phrase_part (
  theorem_id INTEGER NOT NULL, ordinal INTEGER NOT NULL, part INTEGER NOT NULL,
  declaration TEXT NOT NULL REFERENCES quotation,
  start_token INTEGER NOT NULL CHECK(start_token>=0),
  stop_token INTEGER NOT NULL CHECK(stop_token>start_token),
  PRIMARY KEY (theorem_id, ordinal, part),
  FOREIGN KEY (theorem_id, ordinal) REFERENCES phrase
) WITHOUT ROWID;
CREATE TABLE attribution (
  theorem_id INTEGER NOT NULL REFERENCES theorem, slug TEXT NOT NULL REFERENCES person,
  direct INTEGER NOT NULL CHECK(direct IN (0,1)), PRIMARY KEY (theorem_id,slug)
) WITHOUT ROWID;
"""

LOOKUPS = """
CREATE INDEX quotation_by_paragraph ON quotation(paragraph_id);
CREATE INDEX phrase_by_list ON phrase_part(declaration);
CREATE INDEX quotation_by_module ON quotation(module);
CREATE INDEX theorem_by_module ON theorem(module);
CREATE INDEX antt_by_batch ON antt(batch);
CREATE INDEX alias_spelling ON alias(spelling);
CREATE INDEX location_by_section ON location(book,section,slug);
CREATE INDEX attribution_by_name ON attribution(slug,direct,theorem_id);
CREATE INDEX results_by_source ON theorem(citation_id);
CREATE INDEX citations_by_paragraph ON cites(paragraph_id,citation_id);
CREATE VIEW by_name AS
  SELECT a.slug, p.english, p.hebrew, a.direct, t.id AS theorem_id, t.name,
         t.title, c.source, t.module, t.line
  FROM attribution a JOIN person p ON p.slug=a.slug
  JOIN theorem t ON t.id=a.theorem_id JOIN citation c ON c.id=t.citation_id;
CREATE VIEW by_paragraph AS
  SELECT p.book, p.section, p.number, t.id AS theorem_id, t.name, t.title,
         c.source, c.paragraph_count, t.module, t.line
  FROM paragraph p JOIN cites s ON p.id=s.paragraph_id
  JOIN citation c ON c.id=s.citation_id JOIN theorem t ON t.citation_id=c.id;
"""


def populate(db, books, people, rows, positions, translations, word_sources, locate, readings=()):
    db.executescript(SCHEMA)
    points = {}
    for title, book in books.items():
        db.execute("INSERT INTO tractate VALUES (?,?,?)",
                   (title, book["heTitle"], book["tradition"]))
        for order, (label, size) in enumerate(book["sections"].items(), 1):
            db.execute("INSERT INTO section VALUES (?,?,?,?)", (title, label, order, size))
            for n in range(1, size+1):
                point = (title, label, n)
                points[point] = len(points)+1
    db.executemany("INSERT INTO paragraph VALUES (?,?,?,?)",
                   ((i, *point) for point, i in points.items()))
    for row in readings:
        title, span = resolve(books, row["source"])
        (key, n), = paragraphs(span)
        db.execute("INSERT INTO name_reading VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                   (points[title, key, n], row["occurrence"], *row["offsets"], *row["tokens"],
                    *row["readings"], row["line"]))
    for slug, record in people.items():
        db.execute("INSERT INTO person VALUES (?,?,?,?,?,?,?,?,?,?)",
                   (slug, record["en"], record["he"] or None, record["era"], record["group"],
                    record.get("identityNote"), record.get("passage"), record.get("work"),
                    record.get("collective"), record.get("supplied")))
        db.executemany("INSERT INTO alias VALUES (?,?,?)",
                       ((slug, n, a) for n, a in enumerate(record["aliases"], 1)))
        db.executemany("INSERT INTO location VALUES (?,?,?)",
                       ((slug, t, s) for t, keys in record["locations"].items() for s in keys))

    citations = {}
    for i, r in enumerate(rows, 1):
        source = r["source"]
        if source not in citations:
            citation = len(citations) + 1
            citations[source] = (citation, r["url"])
            if source.startswith("Mishnah "):
                kind, included = "mishnah", []
            else:
                title, spans = resolve(books, source)
                included = [points[title, k, n] for k, n in paragraphs(spans)]
                kind = "numbered" if spans else "section"
            db.execute("INSERT INTO citation VALUES (?,?,?,?,?)",
                       (citation, source, r["url"], kind, len(included)))
            db.executemany("INSERT INTO cites VALUES (?,?)",
                           ((citation, n) for n in included))
        citation, url = citations[source]
        require(url == r["url"], f"Inconsistent URLs for {source}")
        db.execute("INSERT INTO theorem VALUES (?,?,?,?,?,?,?,?,?)",
                   (i, r["theorem"], citation, r["title"], r["note"], r["module"],
                    r["line"], r["type"], r["proof"]))
        direct = set(r["direct"])
        db.executemany("INSERT INTO attribution VALUES (?,?,?)",
                       ((i, slug, int(slug in direct)) for slug in sorted(set(r["people"]))))
    for i, (row, proof) in enumerate(zip(rows, translations, strict=True), 1):
        require(row["theorem"] == proof["theorem"], f"Wrong AnTT translation at row {i}")
        db.execute("INSERT INTO antt VALUES (?,?,?,?,?,?,?,?,?)",
                   (i, proof["file"], proof["symbol"], proof["line"], proof["equation"],
                    proof["batch"], proof["items"], json.dumps(proof["axioms"]), proof["code"]))
    db.executemany("INSERT INTO quotation VALUES (?,?,?,?,?,?,?,?)", (
        (name, "VerifiedTalmud." + name.split(".")[1], points[title, key, n], start, stop,
         *word_sources[name])
        for name, title, key, n, start, stop in positions))
    for i, r in enumerate(rows, 1):
        for ordinal, (text, parts) in enumerate(locate(r["type"]), 1):
            db.execute("INSERT INTO phrase VALUES (?,?,?)", (i, ordinal, text))
            db.executemany("INSERT INTO phrase_part VALUES (?,?,?,?,?,?)", (
                (i, ordinal, n, positions[k][0], start, stop)
                for n, (k, start, stop) in enumerate(parts, 1)))
    db.executescript(LOOKUPS)


def check(db, report):
    stats = report["names"]
    counts = report["talmud"]
    quotes = report["quotations"]
    queries = {
        "SELECT COUNT(*) FROM phrase_part f JOIN quotation q USING(declaration) "
        "WHERE f.start_token<q.start_token OR f.stop_token>q.stop_token": 0,
        "SELECT COUNT(*) FROM phrase f WHERE NOT EXISTS (SELECT 1 FROM phrase_part p "
        "WHERE f.theorem_id=p.theorem_id AND f.ordinal=p.ordinal)": 0,
        "SELECT COUNT(*) FROM quotation": quotes["wordLists"],
        "SELECT COUNT(DISTINCT module) FROM quotation": quotes["modules"],
        "SELECT COUNT(DISTINCT paragraph_id) FROM quotation": quotes["distinctParagraphs"],
        "SELECT COALESCE(SUM(stop_token-start_token),0) FROM quotation": quotes["tokens"],
        "SELECT COUNT(*) FROM theorem": report["statements"],
        "SELECT COUNT(*) FROM theorem JOIN antt ON id=theorem_id": report["statements"],
        "SELECT COUNT(*) FROM person": stats["profiles"],
        "SELECT COUNT(*) FROM alias": stats["aliases"],
        "SELECT COUNT(*) FROM location": stats["sectionLinks"],
        "SELECT COUNT(DISTINCT slug) FROM location": stats["withLocations"],
        "SELECT COUNT(DISTINCT slug) FROM by_name WHERE direct=1": stats["direct"],
        "SELECT COUNT(DISTINCT slug) FROM by_name": stats["linkedToStatements"],
        "SELECT COUNT(DISTINCT theorem_id) FROM attribution WHERE direct=1":
            stats["statementsWithDirectNames"],
        "SELECT COUNT(*) FROM paragraph": counts["paragraphs"],
        "SELECT COUNT(DISTINCT paragraph_id) FROM cites": counts["explicitlyCited"],
        "SELECT COUNT(DISTINCT paragraph_id) FROM cites JOIN citation ON citation_id=id "
        "WHERE paragraph_count=1": counts["individuallyCited"],
        "SELECT COUNT(*) FROM citation WHERE kind='section'": len(report["unnumberedCitations"]),
        "SELECT COUNT(*) FROM theorem JOIN citation c ON citation_id=c.id WHERE kind='mishnah'":
            report["standaloneMishnah"]["statements"],
        "SELECT COUNT(*) FROM citation c WHERE paragraph_count <> "
        "(SELECT COUNT(*) FROM cites WHERE citation_id=c.id)": 0,
    }
    for sql, expected in queries.items():
        got = db.execute(sql).fetchone()[0]
        require(got == expected, f"{sql}: expected {expected}, got {got}")
    require(db.execute("PRAGMA foreign_key_check").fetchone() is None, "Broken foreign key")
    require(db.execute("PRAGMA integrity_check").fetchall() == [("ok",)], "Damaged database")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("register", type=Path, help="JSON or gzip JSON from scripts/export.py")
    parser.add_argument("output", type=Path, help="new SQLite file")
    args = parser.parse_args()
    require(not args.output.exists(), "Choose a new output filename")
    books, names = load_index()
    rows = load_rows(args.register, names)
    positions = load_quotations(books)
    report = tally(books, names, rows, positions)
    require(report == read(INDEX / "summary.json"), "Report does not match this edition")
    with TemporaryDirectory(dir=args.output.parent) as d:
        temp = Path(d) / "index.sqlite"
        with closing(sqlite3.connect(temp)) as db:
            with db:
                sources = locations(positions)
                populate(db, books, names, rows, positions, pairs(rows), sources,
                         locator(positions, sources), read(INDEX / "name-readings.json"))
                require(db.execute("SELECT count(*), count(DISTINCT paragraph_id), "
                                   "sum(pointed_name<>english_name), sum(pointed_name<>venice_name) "
                                   "FROM name_reading").fetchone() == (18, 15, 15, 1),
                        "Unexpected name readings")
                check(db, report)
        with temp.open("rb") as src, args.output.open("xb") as dst:
            shutil.copyfileobj(src, dst, 1024 * 1024)
    print(f"Checked database written to {args.output}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, sqlite3.Error) as error:
        sys.exit(str(error))
