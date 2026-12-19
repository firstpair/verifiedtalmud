import VerifiedTalmud.Catalog
/-! 103b:1. The flag says whether permitted generally. No. -/
namespace Talmud.LimbNeverPermitted
open Catalog

def words : List String := ["מכללו", "אבל", "אבר", "דלא", "הותר", "מכללו", "לא"]

abbrev applies4048 (permittedGenerally : Bool) : Bool := permittedGenerally

theorem textualCase  :
    ((words.drop 0).take 1 = ["מכללו"]) ∧
    (applies4048 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["אבל", "אבר", "דלא", "הותר", "מכללו", "לא"]) ∧
    (applies4048 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbNeverPermitted
