"""Verify word offsets on small, local examples, without starting Lean."""
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from . import paragraphs as p, quotations as q
else:
    import paragraphs as p
    import quotations as q


def source(folder, title, tradition, text, relative, include=None):
    doc = dict(title=title, language="he", versionTitle=title, license="Test", text=text)
    path = folder / "json/Talmud" / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc), encoding="utf-8")
    raw = json.dumps(text, ensure_ascii=False, separators=(",", ":")).encode()
    witness = dict(path=str(path.relative_to(folder)), edition=title, license="Test",
                   textSha256=sha256(raw).hexdigest())
    if include:
        witness["include"] = include
    return dict(title=title, tradition=tradition, witness=witness)


class QuotationTests(unittest.TestCase):
    def test_exact_tokens(self):
        self.assertEqual(q.words('<big>אָמַר</big> רַב<br>שמואל<sup>1</sup>'
                                 '<i class="footnote">note</i> &lt;א&gt;'),
                         ["אָמַר", "רַב", "שמואל", "<א>"])
        self.assertEqual(q.words('א<i data-overlay="Vilna Pages"></i>ב'), ["אב"])

    def test_positions_and_values(self):
        with TemporaryDirectory() as d:
            folder = Path(d)
            bavli = source(folder, "One", "Bavli", [[], [], ["א <b>ב ג</b> ד"]], "a.json")
            jt = source(folder, "Two", "Yerushalmi", [[["אָמַר רַב"], []]], "b.json")
            more = source(folder, "Two", "Yerushalmi", [[["א"], ["אמר רב"]]],
                          "c.json", ["1:2"])
            jt["supplement"] = more["witness"]
            books = {"One": bavli, "Two": jt}
            positions = [
                ["Talmud.Demo.mid", "One", "2a", 1, 1, 3],
                ["Talmud.Example.first", "Two", "1:1", 1, 0, 1],
                ["Talmud.Example.second", "Two", "1:2", 1, 0, 1],
            ]
            values = q.source_tokens(folder, books, positions)
            self.assertEqual(values, [["ב", "ג"], ["אָמַר"], ["אמר"]])
            q.compare(positions, values, values)
            with self.assertRaisesRegex(ValueError, "Example.first"):
                q.compare(positions, values, [values[0], values[2], values[1]])
            with self.assertRaises(ValueError):
                q.compare(positions, values, values[:-1])
            with self.assertRaises(ValueError):
                q.compare(positions, values, values + values)
            with self.assertRaisesRegex(ValueError, "short source"):
                q.source_tokens(folder, books, [["Talmud.Demo.x", "One", "2a", 1, 1, 5]])
            self.assertEqual(q.query(positions).count("import VerifiedTalmud.Example\n"), 1)
            self.assertIn("#eval IO.println (Lean.toJson Talmud.Demo.mid).compress\n",
                          q.query(positions))

    def test_bad_positions_and_names(self):
        books = {"One": {"sections": {"2a": 2}}}
        good = ["Talmud.Demo.word", "One", "2a", 1, 0, 1]
        with self.assertRaises(ValueError):
            q.query([["Talmud.Demo.word\n#eval 1"]])
        for rows in [[good, good], [[*good[:3], 3, 0, 1]], [[*good[:3], 1, 0, 0]],
                     [[*good[:3], 1, -1, 2]], [["Talmud.A.b!", *good[1:]]]]:
            with self.subTest(rows=rows), patch.object(p, "read", return_value=rows):
                with self.assertRaises(ValueError):
                    p.load_quotations(books)


if __name__ == "__main__":
    unittest.main()
