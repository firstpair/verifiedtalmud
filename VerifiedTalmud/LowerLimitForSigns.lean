import VerifiedTalmud.Catalog
/-! 16b:1. A lower one. A minimum age. -/
namespace Talmud.LowerLimitForSigns
open Catalog

def words : List String := ["למטה"]

abbrev limit3429 : String := "below"

theorem textualCase  :
    ((words.drop 0).take 1 = ["למטה"]) ∧
    (limit3429 = "below") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["למטה"]) ∧
    (limit3429 = "below") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LowerLimitForSigns
