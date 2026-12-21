"""An independent check that quote conversion preserved the surrounding terms."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compare_terms import compare


class TermTests(unittest.TestCase):
    def test_mixed_aliases(self):
        old = ("f =\n  let s1 = List {0} Char in\n"
               "  let s2 : Char = Char-of_nat 1488 in\n"
               "  let s3 = Char-of_nat 1463 in\n"
               "  let s4 : s1 = List-cons-con s3 List-nil-con in\n"
               "  let s5 : String = String-of_list (List-cons-con s2 s4) in\n"
               "  use_word s5")
        self.assertEqual(compare(old, 'f =\n  use_word "אַ"', "name"), 1)
        for bad in ['use_word "א"', 'use_word "אַא"', 'other "אַ"', 'use_word "בַ"']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                compare(old, "f =\n  " + bad, "name")

    def test_keep_the_order_and_the_shared_tail(self):
        head = "(String-of_list (List-cons-con (Char-of_nat 65) List-nil-con))"
        nxt = "(String-of_list (List-cons-con (Char-of_nat 66) List-nil-con))"
        original = "g = List-cons-con " + head + " (List-cons-con " + nxt + " List-nil-con)"
        self.assertEqual(compare(original, 'g = [ "A", "B" ]', "list"), 1)
        prefix = original.removesuffix("List-nil-con)") + "s9)"
        self.assertEqual(compare(prefix, 'g = ("A" ∷ "B" ∷ s9)', "list"), 1)
        for bad in ['g = [ "B", "A" ]', 'g = [ "A", "B" ]', 'g = ("A" ∷ "B" ∷ s8)']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                compare(prefix, bad, "tail")
        with self.assertRaises(ValueError):
            compare(original, 'g = [ "B", "A" ]', "order")

    def test_shadowing(self):
        inner = "(String-of_list (List-cons-con s1 List-nil-con))"
        for binder in ("λ s1.", "λ (s1 : Char)."):
            orig = "h =\n  let s1 = Char-of_nat 65 in\n  use_f (" + binder + " " + inner + ") " + inner
            after = "h =\n  use_f (" + binder + " " + inner + ') "A"'
            self.assertEqual(compare(orig, after, "shadow"), 1)
            with self.assertRaises(ValueError):
                compare(orig, after.replace(inner, '"A"'), "captured variable")

    def test_projection(self):
        a = "bytes =\n  let s2 : String = String-of_list List-nil-con in\n  s2.to_byte_array"
        self.assertEqual(compare(a, 'bytes = "".to_byte_array', "projection"), 1)
        with self.assertRaises(ValueError):
            compare(a, 'bytes = "".other_field', "projection")

    def test_value_and_scalar_are_different(self):
        with self.assertRaises(ValueError):
            compare("a = Char-of_nat 65", 'a = "A"', "type")
        self.assertEqual(compare("a = Char-of_nat 65", 'a = charLit "A"', "scalar"), 1)

    def test_no_extra_terms(self):
        with self.assertRaises(ValueError):
            compare("f = 1\ng = 2\n", "f = 1\n", "missing")

    def test_duplicate_lets_in_disjoint_scopes(self):
        old = ("p = f (\n  let s1 : Char = Char-of_nat 66 in\n"
               "  String-of_list (List-cons-con s1 List-nil-con)) (\n"
               "  let s1 : Char = Char-of_nat 65 in\n"
               "  String-of_list (List-cons-con s1 List-nil-con))")
        self.assertEqual(compare(old, 'p = f "B" "A"', "scopes"), 1)
        with self.assertRaises(ValueError):
            compare(old, 'p = f "B" "B"', "scopes")


if __name__ == "__main__":
    unittest.main()
