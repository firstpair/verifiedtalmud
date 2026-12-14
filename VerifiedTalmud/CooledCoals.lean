import VerifiedTalmud.Catalog
/-! 77a:3–4. The flag records that the coals cooled as they passed from the cherub to Gabriel. The Aramaic gives sixty. -/
namespace Talmud.CooledCoals
open Catalog

def paragraph3 : List String := ["אמר", "רב", "חנא", "בר", "ביזנא", "אמר", "ר'", "שמעון", "חסידא", "אילמלא", "לא", "נצטננו", "גחלים", "מידו", "של", "כרוב", "לידו", "של", "גבריאל", "לא", "נשתיירו", "משונאיהן", "של", "ישראל", "שריד", "ופליט"]
def paragraph4 : List String := ["וכתיב", "(יחזקאל", "ט,", "יא)", "והנה", "האיש", "לבוש", "הבדים", "אשר", "הקסת", "במתניו", "משיב", "דבר", "לאמר", "עשיתי", "כאשר", "צויתני", "א\"ר", "יוחנן", "באותה", "שעה", "הוציאו", "לגבריאל", "מאחורי", "הפרגוד", "ומחיוהו", "שיתין", "פולסי", "דנורא", "אמרו", "ליה", "אי", "לא", "עבדת", "לא", "עבדת", "אי", "עבדת", "אמאי", "לא", "עבדת", "כדפקדוך", "ועוד", "דעבדת", "לית", "לך", "אין", "משיבין", "על", "הקלקלה"]

def words : List String := paragraph3 ++ paragraph4
abbrev remnant (cooled : Bool) := cooled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 2).take 3 = ["חנא", "בר", "ביזנא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 10 = ["אילמלא", "לא", "נצטננו", "גחלים", "מידו", "של", "כרוב", "לידו", "של", "גבריאל"]) ∧
    (remnant c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 52).take 3 = ["שיתין", "פולסי", "דנורא"]) ∧
    (n = 60 → n = 6 * 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CooledCoals
