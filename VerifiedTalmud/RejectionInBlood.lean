import VerifiedTalmud.Catalog
/-! 12b:1. Exists. In blood. -/
namespace Talmud.RejectionInBlood
open Catalog

def words : List String := ["יש", "דחוי", "בדמים"]

abbrev rejection5470 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["יש", "דחוי"]) ∧
    (rejection5470 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["בדמים"]) ∧
    (rejection5470 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RejectionInBlood
