import VerifiedTalmud.Catalog
/-! 29b:16. Represent the two classes expressly mentioned in the mishna. No further condition is attributed to Rav Huna from the opening of his reply. Keep all unmentioned conditions fixed. The attribution to Rav Huna marks the transition to the next comment. -/
namespace Talmud.YavneAndOtherCourts
open Catalog

def words : List String := ["אמרו", "לו", "אחד", "יבנה", "ואחד", "כל", "מקום", "שיש", "בו", "ב\"ד:", "אמר", "רב", "הונא"]

abbrev scopeOfStatement (yavne court : Bool) := yavne || court

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (y c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 8 = ["אחד", "יבנה", "ואחד", "כל", "מקום", "שיש", "בו", "ב\"ד:"]) ∧
    ((scopeOfStatement y c = true ∧ y = false) ↔ y = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases c <;> decide

theorem consequence (x z : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 5 = ["כל", "מקום", "שיש", "בו", "ב\"ד:"] ∧
     (words.drop 10).take 3 = ["אמר", "רב", "הונא"]) ∧
    (scopeOfStatement false x = scopeOfStatement false z ↔ x = z) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases z <;> decide

end Talmud.YavneAndOtherCourts
