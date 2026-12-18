import VerifiedTalmud.Catalog
/-! 49b:1. The same. No. -/
namespace Talmud.HereTooNoDifferent
open Catalog

def words : List String := ["הכא", "נמי", "לא", "שנא"]

abbrev same3328 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הכא", "נמי"]) ∧
    (same3328 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לא", "שנא"]) ∧
    (same3328 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HereTooNoDifferent
