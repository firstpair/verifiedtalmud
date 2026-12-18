import VerifiedTalmud.Catalog
/-! 112b:1. The flag says whether he tilts gently. The fat separates. -/
namespace Talmud.TiltAndPour
open Catalog

def words : List String := ["ומשפייה"]

abbrev mixes3418 (tilted : Bool) : Bool := !tilted

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומשפייה"]) ∧
    (mixes3418 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ומשפייה"]) ∧
    (mixes3418 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiltAndPour
