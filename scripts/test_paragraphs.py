"""Small, offline checks for paragraph coverage and concordance accounting."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import call, patch
from urllib.error import HTTPError

if __package__:
    from . import fetch_sources, paragraphs as p
else:
    import fetch_sources
    import paragraphs as p

BOOKS = {
    "Berakhot": {"tradition": "Bavli", "sections": {"2a": 3, "2b": 2, "3a": 1}},
    "Jerusalem Talmud Peah": {"tradition": "Yerushalmi", "sections": {"1:2": 2}},
}
NAMES = {
    "a": {"aliases": [], "locations": {"Berakhot": ["2a"]}},
    "b": {"aliases": ["second"], "locations": {}},
}


def row(source, who=None, direct=None):
    return dict(source=source, module="VerifiedTalmud.Sample",
                people=who or [], direct=direct or [])


class CitationTests(unittest.TestCase):
    def test_inclusive_and_cross_side(self):
        for hyphen in ("-", "–"):
            _, spans = p.resolve(BOOKS, f"Berakhot 2a:2{hyphen}3a:1")
            self.assertEqual(list(p.paragraphs(spans)),
                             [("2a", 2), ("2a", 3), ("2b", 1), ("2b", 2), ("3a", 1)])
            title, spans = p.resolve(BOOKS, f"Jerusalem Talmud Peah 1:2:1{hyphen}2")
            self.assertEqual(title, "Jerusalem Talmud Peah")
            self.assertEqual(spans, [("1:2", 1, 2)])

    def test_section_only_has_no_credit(self):
        for ref in ("Berakhot 2a", "Jerusalem Talmud Peah 1:2"):
            self.assertEqual(p.resolve(BOOKS, ref)[1], [])
        with self.assertRaisesRegex(ValueError, "uncited"):
            p.tally(BOOKS, NAMES, [row("Berakhot 2a"), row("Mishnah Berakhot 1:1")])

    def test_reject_unknown_and_out_of_range(self):
        for ref in ("Peah 1:2:1", "Berakhot 2c", "Berakhot 2a:3-1", "Berakhot 2a:0",
                    "Berakhot 2a:4", "Berakhot 2b:1-2a:2", "Berakhot 2a:2–3a:2",
                    "Jerusalem Talmud Peah 1:2:1-3", "Jerusalem Talmud Peah 1:2:3"):
            with self.subTest(ref=ref), self.assertRaises(ValueError):
                p.resolve(BOOKS, ref)
        with self.assertRaisesRegex(ValueError, "intermediate"):
            p.resolve({"A": {"sections": {"2a": 1, "3a": 1}}}, "A 2a:1–3a:1")

    def test_union_and_distinct_names(self):
        rows = [row("Berakhot 2a:1-3a:1"), row("Berakhot 2a:2", ["a", "b"], ["a", "a"]),
                row("Berakhot 2a:2"), row("Berakhot 2b"), row("Berakhot 2b"),
                row("Jerusalem Talmud Peah 1:2:1–2"), row("Mishnah Berakhot 1:1")]
        report = p.tally(BOOKS, NAMES, rows)
        self.assertEqual(report["talmud"]["explicitlyCited"], 8)
        self.assertEqual(report["talmud"]["individuallyCited"], 1)
        self.assertEqual(report["talmud"]["citedOnlyInRanges"], 7)
        self.assertEqual(report["talmud"]["statements"], 6)
        self.assertEqual(report["unnumberedCitations"], ["Berakhot 2b"])
        self.assertEqual(report["names"]["direct"], 1)
        self.assertEqual(report["names"]["editorialOnly"], 1)
        self.assertEqual(report["names"]["sectionLinks"], 1)

    def test_enriched_register(self):
        original = dict(source="Berakhot 2a:2", theorem="Test.x", people=["a"])
        record = dict(original, direct=["a"], module="VerifiedTalmud.Sample",
                      line=1, type="True", proof="theorem x : True := trivial")
        with patch.object(p, "module_lines", return_value=[record["proof"]]):
            p.check_export(record, original)
            for change in (dict(line=0), dict(line=2), dict(proof="theorem y : True"),
                           dict(proof="theorem x : True"), dict(proof="True"),
                           dict(direct=["b"]), dict(theorem="Test.y"), dict(type="")):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    p.check_export({**record, **change}, original)
        with tempfile.TemporaryDirectory() as d:
            file = Path(d) / "export.json.gz"
            file.write_bytes(gzip.compress(json.dumps([record]).encode()))
            with patch.object(p, "statements", return_value=[original, original]), \
                    patch.object(p, "module_lines", return_value=[record["proof"]]):
                with self.assertRaisesRegex(ValueError, "Incomplete"):
                    p.load_rows(file, NAMES)

    def test_headings_with_a_shared_prefix(self):
        earlier = dict(theorem="Test.x", people=[])
        line = "theorem xy : True := trivial"
        record = dict(earlier, direct=[], type="True", proof=line,
                      module="VerifiedTalmud.Sample", line=1)
        with patch.object(p, "module_lines", return_value=[line]), \
                self.assertRaisesRegex(ValueError, "Wrong declaration"):
            p.check_export(record, earlier)
        lines = ["/-- Source note. -/", "theorem x : True := trivial"]
        with patch.object(p, "module_lines", return_value=lines):
            p.check_export(dict(record, proof="\n".join(lines)), earlier)

    def test_original_source_and_selected_supplement(self):
        book = dict(title="Jerusalem Talmud Example", tradition="Yerushalmi")
        doc = dict(title=book["title"], language="he", versionTitle="Example",
                   license="Test", text=[[["א"], [], ["ב", "ג"]]])
        witness = dict(path="json/Talmud/Example.json", edition="Example", license="Test",
                       include=["1:3"])
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            path = folder / witness["path"]
            path.parent.mkdir(parents=True)

            def save():
                raw = json.dumps(doc["text"], ensure_ascii=False, separators=(",", ":"))
                path.write_text(json.dumps(doc), encoding="utf-8")
                return sha256(raw.encode()).hexdigest()

            witness["textSha256"] = save()
            self.assertEqual(p.source_sections(folder, book, witness), {"1:3": 2})
            with self.assertRaisesRegex(ValueError, "Missing supplement"):
                p.source_sections(folder, book, dict(witness, include=["1:2"]))
            doc["text"][0][2][0] = "ד"
            save()
            with self.assertRaisesRegex(ValueError, "Changed text"):
                p.source_sections(folder, book, witness)
            doc["text"][0][2] = "אב"
            witness["textSha256"] = save()
            with self.assertRaisesRegex(ValueError, "paragraph array"):
                p.source_sections(folder, book, witness)

    def test_fetch_checks_the_edition_even_if_the_old_generation_is_gone(self):
        book = dict(title="Example", tradition="Bavli")
        doc = dict(title="Example", language="he", versionTitle="Example", license="Test",
                   text=[[], [], ["א", "ב"]])
        body = json.dumps(doc).encode()
        raw = json.dumps(doc["text"], ensure_ascii=False, separators=(",", ":"))
        witness = dict(path="json/Talmud/An example.json", edition="Example", license="Test",
                       generation="123", textSha256=sha256(raw.encode()).hexdigest())
        missing = HTTPError("example", 404, "Missing version", None, None)
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            target = folder / witness["path"]
            with patch.object(fetch_sources, "download", side_effect=[missing, body]) as get:
                self.assertEqual(fetch_sources.fetch(folder, book, witness), {"2a": 2})
                self.assertTrue(missing.closed)
                url = fetch_sources.BASE + "json/Talmud/An%20example.json"
                self.assertEqual(get.call_args_list, [call(url + "?generation=123"), call(url)])
            self.assertEqual(target.read_bytes(), body)
            with patch.object(fetch_sources, "download") as get:
                self.assertEqual(fetch_sources.fetch(folder, book, witness), {"2a": 2})
                with self.assertRaisesRegex(ValueError, "Changed text"):
                    fetch_sources.fetch(folder, book, dict(witness, textSha256="0" * 64))
                self.assertEqual(target.read_bytes(), body)
                get.assert_not_called()
            target.unlink()
            with patch.object(fetch_sources, "download", side_effect=[missing, body]):
                with self.assertRaisesRegex(ValueError, "Changed text"):
                    fetch_sources.fetch(folder, book, dict(witness, textSha256="0" * 64))
                self.assertFalse(target.exists())
            denied = HTTPError("example", 403, "Denied", None, None)
            self.addCleanup(denied.close)
            with patch.object(fetch_sources, "download", side_effect=denied) as get:
                with self.assertRaises(HTTPError):
                    fetch_sources.fetch(folder, book, witness)
                self.assertEqual(get.call_count, 1)

    def test_reject_paths_outside_the_export(self):
        with tempfile.TemporaryDirectory() as d, patch.object(fetch_sources, "download") as get:
            for path in ["/some/file.json", "json/Talmud/../../test.json", "other.json"]:
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "Bad path"):
                    fetch_sources.fetch(Path(d), {}, {"path": path})
            get.assert_not_called()

    def test_dossier_cannot_claim_kernel_links(self):
        original = dict(source="Berakhot 2a:2", theorem="Test.x", people=["a"], direct=["a"])
        with patch.object(p, "statements", return_value=[original]), \
                self.assertRaisesRegex(ValueError, "Export-only"):
            p.load_rows(None, NAMES)


if __name__ == "__main__":
    unittest.main()
