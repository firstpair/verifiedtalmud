import VerifiedTalmud.Catalog
/-! 47a:1. Not so. Soiled hands. -/
namespace Talmud.NotWithSoiledHands
open Catalog

def words : List String := ["ולא", "בידים", "מזוהמות"]

abbrev clean3636 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ולא"]) ∧
    (clean3636 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בידים", "מזוהמות"]) ∧
    (clean3636 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotWithSoiledHands
