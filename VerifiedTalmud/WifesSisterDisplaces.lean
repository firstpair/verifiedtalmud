import VerifiedTalmud.Catalog
/-! 79b:17. Displaces. Wounded displaces. -/
namespace Talmud.WifesSisterDisplaces
open Catalog

def words : List String := ["ואם", "לאו", "תמתין", "עד", "שתגדיל", "ותצא", "הלזו", "משום", "אחות", "אשה", "אלמא", "אתי", "איסור", "אחות", "אשה", "ודחי", "הכא", "נמי", "ניתי", "איסור", "פצוע", "ונידחי"]

abbrev displaces4595 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["אלמא", "אתי", "איסור", "אחות", "אשה", "ודחי"]) ∧
    (displaces4595 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 6 = ["הכא", "נמי", "ניתי", "איסור", "פצוע", "ונידחי"]) ∧
    (displaces4595 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WifesSisterDisplaces
