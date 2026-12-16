import VerifiedTalmud.Catalog
/-! 87a:1. Both activities require the same single resource, the mouth. Model only the proposed inference from incompatibility. Two independent hands make the activities compatible. Covering need not signal a break. -/
namespace Talmud.CompatibilityAndInterruption
open Catalog

def words : List String := ["הכי", "השתא", "התם", "משתא", "וברוכי", "בהדי", "הדדי", "לא", "אפשר", "הכא", "אפשר", "דשחיט", "בחדא", "ומכסי", "בחדא:"]

abbrev impliesStop589 (sharedResource : Bool) (capacity : Nat) := sharedResource && decide (capacity < 2)

theorem textualCase  :
    ((words.drop 2).take 7 = ["התם", "משתא", "וברוכי", "בהדי", "הדדי", "לא", "אפשר"]) ∧
    (impliesStop589 true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["הכא", "אפשר", "דשחיט", "בחדא", "ומכסי", "בחדא:"]) ∧
    (impliesStop589 true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CompatibilityAndInterruption
