"""Test exact list coordinates and fail closed on unsupported expressions."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

if __package__:
    from . import phrases
else:
    import phrases


class PhraseTests(TestCase):
    def test_boundaries(self):
        pieces = [(0, 5, 8), (1, 0, 2), (2, 8, 14)]
        self.assertEqual(phrases.portion(pieces, 2, 4), [(0, 7, 8), (1, 0, 2), (2, 8, 9)])
        self.assertEqual(phrases.portion(pieces, 3, 2), [(1, 0, 2)])
        self.assertEqual(phrases.portion(pieces, 20, 1), [])
        self.assertEqual(phrases.portion(pieces, 10, 10), [(2, 13, 14)])

    def test_combined_and_filtered_lists(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = "VerifiedTalmud/Demo.lean"
            (root / "VerifiedTalmud").mkdir()
            source = ('def joined : List String := Talmud.Other.endA ++ startB\n'
                      'abbrev short := (joined.drop 1).take 2\n'
                      'abbrev atFirst := joined.drop (joined.idxOf "ב")\n'
                      'abbrev edited := short.reverse\n'
                      'abbrev loop := loop\n').encode()
            (root / lean).write_bytes(source)
            inputs = {lean: sha256(source).hexdigest()}
            positions = [("Talmud.Other.endA", "Book", "2a", 1, 7, 9),
                         ("Talmud.Demo.startB", "Book", "2b", 1, 0, 2)]
            loc = {"Talmud.Other.endA": ("a", "words", 5),
                   "Talmud.Demo.startB": ("b", "words", 15)}
            def module(path):
                return path.name, {"words": (5, ["א", "ב"]) if path.name == "a" else (15, ["ג", "ב"])}
            with (patch.object(phrases.p, "ROOT", root), patch.object(phrases.p, "read", return_value=inputs),
                  patch.object(phrases.words, "definitions", side_effect=module),
                  patch.object(phrases.words, "literal", side_effect=lambda x: x),
                  patch.object(phrases.words, "file_hashes", return_value={"a": "a", "b": "b"})):
                locate = phrases.locator(positions, loc)
                clause = 'List.take 2 (List.drop 0 Talmud.Demo.short) = ["ב", "ג"]'
                parts = [["ב ג", [(0, 8, 9), (1, 0, 1)]]]
                self.assertEqual(locate(clause), parts)
                self.assertEqual(locate(clause.replace("short", "atFirst")), parts)
                self.assertEqual(locate(clause.replace("Talmud.Demo.short", phrases.NORMALIZED)), [])
                for wrong in (clause.replace("ב", "א"), clause.replace("short", "edited"),
                              clause.replace("short", "loop"), clause.replace("take 2", "take 4")):
                    with self.assertRaises(ValueError):
                        locate(wrong)


if __name__ == "__main__":
    main()
