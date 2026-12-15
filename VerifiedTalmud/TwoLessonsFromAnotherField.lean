import VerifiedTalmud.Catalog
/-! 58b:6–7. Measure loss by the field’s change in value. Exclusion in the public domain concerns damage payment only and leaves benefit claims aside. Hold a nonincreasing valuation fixed. The location restriction preserves the full field loss there. -/
namespace Talmud.TwoLessonsFromAnotherField
open Catalog

def paragraph6 : List String := ["ואימא", "כוליה", "להכי", "הוא", "דאתא", "לאפוקי", "רה\"ר", "מנלן"]
def paragraph7 : List String := ["אם", "כן", "לכתביה", "רחמנא", "גבי", "תשלומין", "(שמות", "כב,", "ד)", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "בשדה", "אחר", "ל\"ל", "דכתביה", "רחמנא", "גבי", "ובער", "ש\"מ", "תרתי"]

def words : List String := paragraph6 ++ paragraph7
abbrev amount (placeTest publicWay : Bool) (before after : Nat) := if placeTest && publicWay then 0 else before - after

theorem textualCase (b a : Nat) :
    ((words.drop 5).take 3 = ["לאפוקי", "רה\"ר", "מנלן"] ∧
     (words.drop 27).take 4 = ["גבי", "ובער", "ש\"מ", "תרתי"]) ∧
    (amount false true b a ≠ amount true true b a ↔ a < b) := by
  refine ⟨by decide, ?_⟩
  simp [amount] <;> omega

theorem consequence (a b : Nat) :
    ((words.drop 12).take 2 = ["גבי", "תשלומין"] ∧
     (words.drop 17).take 7 = ["מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "בשדה", "אחר"]) ∧
    (a ≤ b → amount true false b a + a = b ∧ amount false false b a = amount true false b a) := by
  refine ⟨by decide, ?_⟩
  simp [amount] <;> omega

end Talmud.TwoLessonsFromAnotherField
