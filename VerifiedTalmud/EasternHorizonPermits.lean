import VerifiedTalmud.Catalog
/-! 5b:1. The flag says whether the east is lit. It permits. -/
namespace Talmud.EasternHorizonPermits
open Catalog

def words : List String := ["האיר", "מזרח", "מתיר"]

abbrev permits2856 (dawn : Bool) : Bool := dawn

theorem textualCase  :
    ((words.drop 0).take 2 = ["האיר", "מזרח"]) ∧
    (permits2856 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["מתיר"]) ∧
    (permits2856 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EasternHorizonPermits
