import VerifiedTalmud.Catalog
/-! 48b:13. Asked. Found needle. -/
namespace Talmud.NeedleFoundDifferent
open Catalog

def words : List String := ["ומאי", "שנא", "ממחט", "שנמצאת"]

abbrev asked4662 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומאי", "שנא"]) ∧
    (asked4662 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["ממחט", "שנמצאת"]) ∧
    (asked4662 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeedleFoundDifferent
