import VerifiedTalmud.Catalog
/-! 2b:1. Not so. No. -/
namespace Talmud.ButHareyAlai
open Catalog

def words : List String := ["אבל", "אמר", "הרי", "עלי", "לא"]

abbrev applies3558 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "אמר", "הרי", "עלי"]) ∧
    (applies3558 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["לא"]) ∧
    (applies3558 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButHareyAlai
