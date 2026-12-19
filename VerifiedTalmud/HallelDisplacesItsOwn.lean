import VerifiedTalmud.Catalog
/-! 28b:1. Displaces. Does not. -/
namespace Talmud.HallelDisplacesItsOwn
open Catalog

def words : List String := ["מאי", "שנא", "הלל", "דדחי", "דידיה", "ומאי", "שנא", "מוסף", "דלא", "דחי", "דידיה"]

abbrev asked4140 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מאי", "שנא", "הלל", "דדחי", "דידיה"]) ∧
    (asked4140 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["ומאי", "שנא", "מוסף", "דלא", "דחי", "דידיה"]) ∧
    (asked4140 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HallelDisplacesItsOwn
