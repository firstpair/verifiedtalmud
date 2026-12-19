import VerifiedTalmud.Catalog
/-! 27b:1. Yes. An axe. -/
namespace Talmud.AxeHandle
open Catalog

def words : List String := ["קתא", "דבורטיא"]

abbrev handle4295 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["קתא"]) ∧
    (handle4295 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["דבורטיא"]) ∧
    (handle4295 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AxeHandle
