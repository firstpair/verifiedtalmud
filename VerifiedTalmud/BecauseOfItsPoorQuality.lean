import VerifiedTalmud.Catalog
/-! 78a:1. The flag says whether the field was poor. Its poor quality. -/
namespace Talmud.BecauseOfItsPoorQuality
open Catalog

def words : List String := ["מפני", "רעתה"]

abbrev eager2886 (poor : Bool) : Bool := poor

theorem textualCase  :
    ((words.drop 0).take 1 = ["מפני"]) ∧
    (eager2886 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["רעתה"]) ∧
    (eager2886 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BecauseOfItsPoorQuality
