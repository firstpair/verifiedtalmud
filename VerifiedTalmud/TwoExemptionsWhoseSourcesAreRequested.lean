import VerifiedTalmud.Catalog
/-! 8b:4. Restrict the comparison to the stated offense. False means outside these two exclusions, without asserting liability. The question concerns any communal offering versus only the individual provisional guilt offering. Leave the derivation to the answer. -/
namespace Talmud.TwoExemptionsWhoseSourcesAreRequested
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "דצבור", "לא", "מחייבי", "קרבן", "בעלמא", "ויחיד", "אשם", "תלוי", "נמי", "לא"]

abbrev excluded (community provisional : Bool) := community || provisional

theorem textualCase (p : Bool) :
    ((words.drop 4).take 5 = ["דצבור", "לא", "מחייבי", "קרבן", "בעלמא"] ∧
     (words.drop 9).take 5 = ["ויחיד", "אשם", "תלוי", "נמי", "לא"]) ∧
    (excluded true p = true ∧ excluded false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 1).take 8 = ["מנא", "הני", "מילי", "דצבור", "לא", "מחייבי", "קרבן", "בעלמא"]) ∧
    (excluded true p ≠ excluded false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoExemptionsWhoseSourcesAreRequested
