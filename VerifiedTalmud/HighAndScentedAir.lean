import VerifiedTalmud.Catalog
/-! 104a:1. The flags say whether the place is high and whether the air is scented. The air is scented too. -/
namespace Talmud.HighAndScentedAir
open Catalog

def words : List String := ["דמדליא", "ובסים", "אוירא"]

abbrev preserving2529 (high scented : Bool) : Bool := high && scented

theorem textualCase  :
    ((words.drop 0).take 1 = ["דמדליא"]) ∧
    (preserving2529 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ובסים", "אוירא"]) ∧
    (preserving2529 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighAndScentedAir
