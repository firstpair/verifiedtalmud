import VerifiedTalmud.Catalog
/-! 22b:1. No. No. -/
namespace Talmud.NotWithinIfPut
open Catalog

def words : List String := ["אינן", "בכי", "יותן"]

abbrev applies4095 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["אינן"]) ∧
    (applies4095 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בכי", "יותן"]) ∧
    (applies4095 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotWithinIfPut
