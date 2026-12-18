import VerifiedTalmud.Catalog
/-! 28b:1. Varieties: 0 the garden kind commonly eaten, 1 wild. No. -/
namespace Talmud.TheGardenVariety
open Catalog

def words : List String := ["בדגנונייתא"]

abbrev meant2515 (variety : Nat) : Bool := variety == 0

theorem textualCase  :
    ((words.drop 0).take 1 = ["בדגנונייתא"]) ∧
    (meant2515 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["בדגנונייתא"]) ∧
    (meant2515 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGardenVariety
