import VerifiedTalmud.Catalog
/-! 5b:1. The aligned question compares Rav’s teaching with Meir’s assessment ruling. Assume a general rationale already reaches the utensil case. Test the logical premise of the question. A narrow reading of the earlier ruling need not cover the second case. -/
namespace Talmud.TheRedundancyQuestionUnderMeirsAssessmentRule
open Catalog

def words : List String := ["ולרבי", "מאיר", "למאי", "איצטריך"]

abbrev cited := «rabbi-meir»
abbrev extendsToUtensil (generalRule specificTeaching : Bool) := generalRule || specificTeaching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ולרבי", "מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["ולרבי", "מאיר", "למאי", "איצטריך"]) ∧
    (cited = «rabbi-meir» ∧ extendsToUtensil true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 2 = ["למאי", "איצטריך"]) ∧
    (extendsToUtensil g true ≠ extendsToUtensil g false ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheRedundancyQuestionUnderMeirsAssessmentRule
