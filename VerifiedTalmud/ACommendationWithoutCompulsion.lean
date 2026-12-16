import VerifiedTalmud.Catalog
/-! 49b:1. In this reading of support for a daughter, the absence of a binding duty by itself allows either lower category. The scale separates a mitzva in the passage’s narrower sense from both an obligation and the absence of either. -/
namespace Talmud.ACommendationWithoutCompulsion
open Catalog

def words : List String := ["דאפילו", "בתו", "חובה", "הוא", "דליכא", "הא", "מצוה", "איכא"]

abbrev levels649 (duty mitzva : Bool) := if duty then 2 else if mitzva then 1 else 0

theorem textualCase (m : Bool) :
    ((words.drop 0).take 5 = ["דאפילו", "בתו", "חובה", "הוא", "דליכא"]) ∧
    (levels649 false m < 2 ∧ (levels649 false m = 1 ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 5).take 3 = ["הא", "מצוה", "איכא"]) ∧
    (levels649 false false < levels649 false true ∧ levels649 false true < levels649 true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ACommendationWithoutCompulsion
