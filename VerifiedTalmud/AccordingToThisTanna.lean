import VerifiedTalmud.Catalog
/-! 40b:1. The flag says whether only a rabbinic decree was violated. The one who calls such violators transgressors. -/
namespace Talmud.AccordingToThisTanna
open Catalog

def words : List String := ["כי", "האי", "תנא"]

abbrev transgressor2567 (rabbinicOnly : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["כי", "האי"]) ∧
    (transgressor2567 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["תנא"]) ∧
    (transgressor2567 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccordingToThisTanna
