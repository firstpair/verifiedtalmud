"""Check the two portable readers against the same short register."""
from base64 import b64decode
from contextlib import closing
import gzip
import json
import re
import sqlite3
import unittest

if __package__:
    from . import database, pairs, paragraphs, reader
else:
    import database
    import pairs
    import paragraphs
    import reader


def record(source, who=None, direct=None):
    return dict(source=source, url="https://www.sefaria.org/Berakhot.2a.1",
                theorem="Talmud.Sample." + source.replace(" ", "_"),
                title="A title with </script>", note="Editorial note",
                module="VerifiedTalmud.Sample", proof="theorem x : True := trivial",
                type="True", line=1, people=who or [], direct=direct or [])


class ReaderTests(unittest.TestCase):
    def setUp(self):
        self.books = {"Berakhot": {"title": "Berakhot", "heTitle": "ברכות",
                                  "tradition": "Bavli", "sections": {"2a": 2, "2b": 1}}}
        self.names = {
            "a": dict(id="a", en="One", he="א", era="Mishnaic", group="Other figures",
                      aliases=["First"], locations={"Berakhot": ["2a"]}),
            "b": dict(id="b", en="Two", he="", era="Biblical", group="Kings",
                      aliases=[], locations={}),
        }
        self.rows = [
            record("Berakhot 2a:1–2b:1", ["a", "b"], ["a", "a"]),
            record("Berakhot 2a:2"), record("Berakhot 2b"), record("Mishnah Berakhot 1:1"),
        ]
        self.positions = [["Talmud.Sample.words", "Berakhot", "2a", 2, 4, 8]]
        self.locate = lambda _: [["א ב", [(0, 5, 7)]]]
        self.words = {"Talmud.Sample.words": ("AnTT/sources/src/VerifiedTalmud/Sample.antt", "words", 17)}
        self.report = paragraphs.tally(self.books, self.names, self.rows, self.positions)
        self.translations = [
            dict(theorem=r["theorem"], file="Sample.antt", symbol=f"sample{i}", line=3*i+1,
                 equation=3*i+2, batch="example", items=100, axioms=["Prim.Axiom.lem"],
                 code=f"pub sample{i} : 0 ≡ 0\nsample{i} = refl")
            for i, r in enumerate(self.rows)
        ]

    def test_paired_declarations(self):
        source = "\n\n".join(p["code"] for p in self.translations)
        found = pairs.declarations(source + "\n")
        for p in self.translations:
            self.assertEqual(found[p["symbol"]], (p["line"], p["equation"], p["code"]))
        source = "pub answer : n ≡ n\nunfolding n\nanswer =\n  refl"
        self.assertEqual(pairs.declarations(source)["answer"], (1, 3, source))
        with self.assertRaises(ValueError):
            pairs.declarations(source + "\n\n" + source)
        with self.assertRaises(ValueError):
            pairs.declarations(source + "\npub other : X")

    def test_pair_blocks(self):
        block, = pairs.blocks(self.translations)
        self.assertEqual(json.loads(gzip.decompress(block)),
                         {p["theorem"]: p for p in self.translations})
        with self.assertRaises(ValueError):
            list(pairs.blocks(self.translations * 2))

    def test_html_blocks(self):
        meta, body = reader.pack(self.books, self.names, self.rows, self.report, "v1.1.0",
                                 self.positions, self.words, self.locate)

        def unpack(script):
            self.assertEqual(script.count("</script>"), 1)
            encoded = re.search(r">([A-Za-z0-9+/=]+)<", script).group(1)
            return json.loads(gzip.decompress(b64decode(encoded)))

        catalog = unpack(meta)
        self.assertEqual(catalog["quotations"], [["Talmud.Sample.words", 0, "2a", 2, 4, 8, 17, False]])
        self.assertEqual(catalog["names"][0]["he"], "א")
        self.assertEqual(catalog["sources"][0][3], [["2a", 1, 2], ["2b", 1, 1]])
        self.assertEqual(catalog["results"][0][0], self.rows[0]["title"])
        self.assertEqual(catalog["results"][0][2:4], [[0], [1]])
        self.assertEqual(unpack(body)[0][3], [["א ב", [[0, 5, 7]]]])
        self.assertEqual(unpack(body)[2][2], self.rows[2]["proof"])

    def test_database(self):
        with closing(sqlite3.connect(":memory:")) as db:
            database.populate(db, self.books, self.names, self.rows, self.positions,
                              self.translations, self.words, self.locate)
            database.check(db, self.report)
            self.assertEqual(db.execute(
                "SELECT t.name,a.proof FROM theorem t JOIN antt a ON a.theorem_id=t.id ORDER BY t.id"
            ).fetchall(), [(p["theorem"], p["code"]) for p in self.translations])
            self.assertEqual(db.execute(
                "SELECT text, start_token, stop_token FROM phrase JOIN phrase_part "
                "USING(theorem_id,ordinal) WHERE theorem_id=1").fetchall(), [("א ב", 5, 7)])
            self.assertEqual(db.execute(
                "SELECT antt_file,antt_symbol,antt_line FROM quotation").fetchall(), list(self.words.values()))
            self.assertEqual(db.execute(
                "SELECT module,number,start_token,stop_token FROM quotation "
                "JOIN paragraph ON paragraph_id=id").fetchall(),
                [("VerifiedTalmud.Sample", 2, 4, 8)])
            self.assertEqual(db.execute(
                "SELECT slug,direct FROM by_name ORDER BY slug").fetchall(),
                [("a", 1), ("b", 0)])
            self.assertEqual(db.execute(
                "SELECT source FROM by_paragraph WHERE section='2b'").fetchall(),
                [("Berakhot 2a:1–2b:1",)])
            self.assertEqual(db.execute(
                "SELECT COUNT(*) FROM by_paragraph WHERE number=2").fetchone()[0], 2)
            self.assertEqual(db.execute(
                "SELECT hebrew FROM person WHERE slug='b'").fetchone()[0], None)

    def test_wrong_translation_order(self):
        with closing(sqlite3.connect(":memory:")) as db, self.assertRaises(ValueError):
            database.populate(db, self.books, self.names, self.rows, self.positions,
                              reversed(self.translations), self.words, self.locate)


if __name__ == "__main__":
    unittest.main()
