import VerifiedTalmud.Catalog
/-! 129b:1. The flag says whether it is forbidden even to others. Not called food. -/
namespace Talmud.NotFoodForOthers
open Catalog

def words : List String := ["לאחרים", "אין", "קרוי", "אוכל"]

abbrev food2996 (forbiddenToOthers : Bool) : Bool := !forbiddenToOthers

theorem textualCase  :
    ((words.drop 0).take 1 = ["לאחרים"]) ∧
    (food2996 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["אין", "קרוי", "אוכל"]) ∧
    (food2996 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotFoodForOthers
