"""Check occurrence joins and literal spelling in the small name comparison."""
from unittest import TestCase

if __package__:
    from . import readings
else:
    import readings


class ReadingTests(TestCase):
    @classmethod
    def setUpClass(cls):
        root = readings.p.ROOT
        cls.lean = (root / "VerifiedTalmud/NameWitnesses.lean").read_text(encoding="utf8")
        cls.antt = (root / "AnTT/sources/src/VerifiedTalmud/NameWitnesses.antt").read_text(encoding="utf8")

    def test_duplicate_english_keeps_both_positions(self):
        sample, labels, lines = readings.lean_sample(self.lean)
        self.assertEqual(sample, readings.translated_sample(self.antt))
        a, b = sample[:2]
        self.assertEqual((a[0], a[5]), (b[0], b[5]))
        self.assertEqual((a[1], b[1]), (1, 2))
        self.assertEqual((a[2], b[2]), ((70, 71, 109), (82, 83, 125)))
        self.assertNotEqual(labels[a[3]], labels[b[3]])
        self.assertEqual(lines[:2], [24, 25])

    def test_reject_duplicate_key_or_unknown_spelling(self):
        for amended in (self.lean.replace('10:3:2", 2,', '10:3:2", 1,', 1),
                        self.lean.replace('some «rabbi-yonatan»', 'some «new-name»', 1)):
            with self.assertRaises(ValueError):
                readings.lean_sample(amended)

    def test_reject_missing_or_ambiguous_translated_sample(self):
        for amended in ("", self.antt * 2, self.antt.replace("occurrence = 1;", "occurrence = x;", 1)):
            with self.assertRaises(ValueError):
                readings.translated_sample(amended)

    def test_changed_antt_letter_or_offset_detected(self):
        sample = readings.lean_sample(self.lean)[0]
        for amended in (self.antt.replace("Char-of_nat 74 ", "Char-of_nat 75 ", 1),
                        self.antt.replace("offsets = List-cons-con 70 ", "offsets = List-cons-con 71 ", 1)):
            self.assertNotEqual(sample, readings.translated_sample(amended))
