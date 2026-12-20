"""Closed-fragment checks for the AnTT quotation decoder."""
import unittest

if __package__:
    from .translated_words import literal
else:
    from translated_words import literal


class LiteralTests(unittest.TestCase):
    def test_codepoints(self):
        self.assertEqual(literal("""
          let s1 = List-cons {0} {α = String} in
          let s2 = List {0} Char in
          let s3 : Char = Char-of_nat 1488 in
          let s4 : s2 = List-cons-con (Char-of_nat 1464) List-nil-con in
          let s5 : String = String-of_list (List-cons-con s3 s4) in
          s1 s5 (s1 (String-of_list (List-cons-con s3 List-nil-con))
            (List-cons-con s5 List-nil-con))
        """), ["אָ", "א", "אָ"])

    def test_reject_unrecognized_input(self):
        for s in ("", "s1", "List-cons-con 65 List-nil-con", "List-nil-con extra",
                  "(List-nil-con", "List-cons-con (Char-of_nat 1488) List-nil-con",
                  "let s1 = String-of_list (List-cons-con (Char-of_nat 55296) List-nil-con) in s1",
                  "let s1 = List-nil-con in let s1 = List-nil-con in s1",
                  "let s1 = List-append in s1"):
            with self.subTest(s=s), self.assertRaises(ValueError):
                literal(s)
