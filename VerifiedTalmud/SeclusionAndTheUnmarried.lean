import VerifiedTalmud.Catalog
/-! 21b:1. Decreed. Also. -/
namespace Talmud.SeclusionAndTheUnmarried
open Catalog

def words : List String := ["על", "הייחוד", "ועל", "הפנויה"]

abbrev decrees3658 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["על", "הייחוד"]) ∧
    (decrees3658 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["ועל", "הפנויה"]) ∧
    (decrees3658 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeclusionAndTheUnmarried
