import VerifiedTalmud.Catalog
/-! 55a:1. The flag says whether it is ultimately consecrated. It has no ultimate consecration. -/
namespace Talmud.NotUltimatelyConsecrated
open Catalog

def words : List String := ["באמצע", "הקדש", "ליתא", "אמר", "ליה", "לפי", "שאינה", "בסוף", "הקדש"]

abbrev intermediate2731 (ultimate : Bool) : Bool := ultimate

theorem textualCase  :
    ((words.drop 0).take 3 = ["באמצע", "הקדש", "ליתא"]) ∧
    (intermediate2731 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["לפי", "שאינה", "בסוף", "הקדש"]) ∧
    (intermediate2731 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotUltimatelyConsecrated
