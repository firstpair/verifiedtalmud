import VerifiedTalmud.Catalog
/-! 98a:1. No difference. No difference. -/
namespace Talmud.NoDifferenceEitherWay
open Catalog

def words : List String := ["לא", "שנא", "הכי", "ולא", "שנא", "הכי"]

abbrev differs3702 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["לא", "שנא", "הכי"]) ∧
    (differs3702 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ולא", "שנא", "הכי"]) ∧
    (differs3702 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDifferenceEitherWay
