import VerifiedTalmud.Catalog
/-! 102a:1. For burning. Burning. -/
namespace Talmud.WoodForBurning
open Catalog

def words : List String := ["סתם", "עצים", "להסקה", "הן", "עומדין"]

abbrev burning4429 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["סתם", "עצים"]) ∧
    (burning4429 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["להסקה", "הן", "עומדין"]) ∧
    (burning4429 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoodForBurning
