"""Regression tests for the public reader and the stock project checks."""
from copy import deepcopy
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parents[1]
READING = ROOT / "reading"
sys.path.insert(0, str(TOOLS))
import collection as c


class TextChecks(unittest.TestCase):
    def test_quoted_scalars(self):
        c.compare_literals("test", '"אַ" "ס" "sea" "Ἀ" "\\n" "\\\\"',
                           r'"\u{5d0}\u{5b7}" "\u{5e1}" "s\x65a" "Ἀ" "\n" "\\"')

    def test_literal_counts(self):
        # Two identical words count twice. A bare maqaf has no combining marks.
        names = '"אַ" "אַ" "ב" "־" "é" "\\n" ""'
        stock = r'"\u{5d0}\u{5b7}" "\u{5d0}\u{5b7}" "\u{5d1}" "\u{5be}" "é" "\n" ""'
        self.assertEqual(c.compare_literals("test", names, stock),
                         dict(strings=7, scalars=8, hebrew=3, pointed=2))
        self.assertEqual(c.compare_literals("test", "", ""),
                         dict(strings=0, scalars=0, hebrew=0, pointed=0))

    def test_missing_word_or_mark(self):
        for source in (r'"\u{5d0}" "sea"', r'"\u{5d0}\u{5b7}"', r'"sea" "\u{5d0}\u{5b7}"'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                c.compare_literals("test", '"אַ" "sea"', source)

    def test_no_normalization(self):
        with self.assertRaises(ValueError):
            c.compare_literals("test", '"é"', r'"e\u{301}"')

    def test_no_unescaped_controls(self):
        with self.assertRaises(ValueError):
            c.compare_literals("test", '"\u200f"', r'"\u{200f}"')
        with self.assertRaises(ValueError):
            c.compare_literals("test", '"ס"', '"ס"')

    def test_bad_escape(self):
        for s in (r'"\u{d800}"', r'"\u{110000}"', r'"\z"'):
            with self.subTest(s=s), self.assertRaises(ValueError):
                c.compare_literals("test", '""', s)


class FileChecks(unittest.TestCase):
    def test_paths(self):
        for name in ("", ".", "x/./a", "/tmp", "src/../x", "x//a", "x\\a"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                c.safe(name)

    def test_changed_source(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            lib = root / "src/Lib.antt"
            lib.parent.mkdir()
            lib.write_bytes(b"one")
            initial = c.source_digest(root)
            lib.write_bytes(b"two")
            self.assertNotEqual(initial, c.source_digest(root))
            lib.write_bytes(b"one")
            self.assertEqual(initial, c.source_digest(root))
            # The stock download stores identical files as read-only hard links.
            os.link(lib, root / "src/Another.antt")
            self.assertNotEqual(initial, c.source_digest(root))
            self.assertEqual(c.source_digest(root, {}), c.source_digest(root))

    def test_unexpected_sources(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            lib = root / "src/Lib.antt"
            lib.parent.mkdir()
            lib.write_bytes(b"lib")
            (root / "src/Other.antt").symlink_to(lib)
            with self.assertRaises(ValueError):
                c.source_digest(root)
            (root / "src/Other.antt").unlink()
            (root / "src/foo.txt").write_bytes(b"x")
            with self.assertRaises(ValueError):
                c.source_digest(root)

    def test_edited_mirror(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            name = "sources/src/Example.antt"
            path = root / (name + ".in")
            path.parent.mkdir(parents=True)
            path.write_bytes(b"x")
            digest = c.digest(path)
            lookup = {name: (digest, digest, digest)}
            self.assertEqual(path, c.mirror(root, lookup, name, digest))
            path.write_bytes(b"y")
            with self.assertRaises(ValueError):
                c.mirror(root, lookup, name, digest)
            with self.assertRaises(ValueError):
                c.mirror(root, {}, name, digest)


class ReportChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        reports = c.receipts(READING)
        cls.label = next(iter(reports))
        cls.row = reports[cls.label]
        cls.manifest = c.manifest(ROOT, cls.label)

    def check(self, row):
        return c.load_batch(self.manifest, self.label, row)

    def test_pair(self):
        self.check(self.row)

    def test_number_or_identity_changed(self):
        for key, value in (("batch", "other"), ("each", self.row["each"] + 1),
                           ("targets", 0), ("manifest_sha256", "0" * 64), ("extensions", []),
                           ("parallel", False), ("cache_sha256", "missing"), ("workers", 0)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check({**self.row, key: value})

    def test_one_kernel_missing(self):
        row = deepcopy(self.row)
        del row["kernels"]["proved"]
        with self.assertRaises(ValueError):
            self.check(row)

    def test_different_kernel_results(self):
        for field in ("items", "modules"):
            row = deepcopy(self.row)
            row["kernels"]["new"][field] += 1
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check(row)

    def test_serial_calls(self):
        row = deepcopy(self.row)
        row["started"], row["elaborated"], row["finished"] = 1, 2, 8
        row["kernels"]["new"].update(start=3, end=5)
        row["kernels"]["proved"].update(start=5, end=7)
        with self.assertRaises(ValueError):
            self.check(row)

    def test_changed_index(self):
        with TemporaryDirectory() as temp:
            folder = Path(temp)
            (folder / "theorems.json").write_bytes(b"{}")
            with self.assertRaises(ValueError):
                c.theorems(folder, READING)


if __name__ == "__main__":
    unittest.main()
