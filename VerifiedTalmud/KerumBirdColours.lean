import VerifiedTalmud.Catalog
/-! 6b:23–25. Rav Dimi describes a single bird turning several colours. Read several as at least two. Count fire and water as one judgment each. -/
namespace Talmud.KerumBirdColours
open Catalog

def paragraph23 : List String := ["ר'", "יוחנן", "ור'", "אלעזר", "דאמרי", "תרוייהו", "כיון", "שנצטרך", "אדם", "לבריות", "פניו", "משתנות", "ככרום", "שנאמר", "כרום", "זלות", "לבני", "אדם"]
def paragraph24 : List String := ["מאי", "כרום", "כי", "אתא", "רב", "דימי", "אמר", "עוף", "אחד", "יש", "בכרכי", "הים", "וכרום", "שמו", "וכיון", "שחמה", "זורחת", "מתהפך", "לכמה", "גוונין"]
def paragraph25 : List String := ["ר'", "אמי", "ור'", "אסי", "דאמרי", "תרוייהו", "כאילו", "נדון", "בשני", "דינים", "אש", "ומים", "שנאמר", "(תהלים", "סו,", "יב)", "הרכבת", "אנוש", "לראשנו", "באנו", "באש", "ובמים:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «rav-dimi» then decide ((words.drop 23).take 1 = ["דימי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 39).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 41).take 1 = ["אסי"]) else
  false

theorem textualCase (b g : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 25).take 13 = ["עוף", "אחד", "יש", "בכרכי", "הים", "וכרום", "שמו", "וכיון", "שחמה", "זורחת", "מתהפך", "לכמה", "גוונין"]) ∧
    (b = 1 → 2 ≤ g → b < g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f w : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 44).take 6 = ["כאילו", "נדון", "בשני", "דינים", "אש", "ומים"]) ∧
    (f = 1 → w = 1 → f + w = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.KerumBirdColours
