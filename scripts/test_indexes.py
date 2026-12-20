"""Check the two portable readers against the same short register."""
from base64 import b64decode
from contextlib import closing
import gzip
import json
import re
import sqlite3
import unittest

if __package__:
    from . import database, paragraphs, reader
else:
    import database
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
        self.report = paragraphs.tally(self.books, self.names, self.rows, self.positions)

    def test_html_blocks(self):
        meta, body = reader.pack(self.books, self.names, self.rows, self.report, "v1.0.0", self.positions)

        def unpack(script):
            self.assertEqual(script.count("</script>"), 1)
            encoded = re.search(r">([A-Za-z0-9+/=]+)<", script).group(1)
            return json.loads(gzip.decompress(b64decode(encoded)))

        catalog = unpack(meta)
        self.assertEqual(catalog["quotations"], [["Talmud.Sample.words", 0, "2a", 2, 4, 8]])
        self.assertEqual(catalog["names"][0]["he"], "א")
        self.assertEqual(catalog["sources"][0][3], [["2a", 1, 2], ["2b", 1, 1]])
        self.assertEqual(catalog["results"][0][0], self.rows[0]["title"])
        self.assertEqual(catalog["results"][0][2:4], [[0], [1]])
        self.assertEqual(unpack(body)[2][2], self.rows[2]["proof"])

    def test_database(self):
        with closing(sqlite3.connect(":memory:")) as db:
            database.populate(db, self.books, self.names, self.rows, self.positions)
            database.check(db, self.report)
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


if __name__ == "__main__":
    unittest.main()
