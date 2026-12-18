import VerifiedTalmud.Catalog
/-! 19a:1. The flag says whether she is released from her father. Both are released. -/
namespace Talmud.IsTheMatterDifferent
open Catalog

def words : List String := ["מי", "שאני"]

abbrev differ3006 (released : Bool) : Bool := !released

theorem textualCase  :
    ((words.drop 0).take 1 = ["מי"]) ∧
    (differ3006 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["שאני"]) ∧
    (differ3006 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsTheMatterDifferent
