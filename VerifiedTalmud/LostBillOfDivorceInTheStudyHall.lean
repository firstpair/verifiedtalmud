import VerifiedTalmud.Catalog
/-! 19a:1. The flags mark a distinguishing mark, visual recognition and that the claimant is a Torah scholar. If returned for a mark, signs count by Torah law, and the bill goes back to anyone. Recognition alone suffices only for a Torah scholar, not an ordinary person. -/
namespace Talmud.LostBillOfDivorceInTheStudyHall
open Catalog

def words : List String := ["אירכס", "ליה", "גיטא", "בי", "מדרשא", "אמר", "אי", "סימנא", "אית", "לי", "בגויה", "אי", "טביעות", "עינא", "אית", "לי", "בגויה", "אהדרוה", "ניהליה", "אמר", "לא", "ידענא", "אי", "משום", "סימנא", "אהדרוה", "ניהלי", "וקא", "סברי", "סימנין", "דאורייתא", "אי", "משום", "טביעות", "עינא", "אהדרוה", "ניהלי", "ודוקא", "צורבא", "מדרבנן", "אבל", "איניש", "דעלמא", "לא"]

abbrev returned (sign recognition scholar : Bool) : Bool := sign || (recognition && scholar)

theorem textualCase (r s : Bool) :
    ((words.drop 22).take 9 = ["אי", "משום", "סימנא", "אהדרוה", "ניהלי", "וקא", "סברי", "סימנין", "דאורייתא"]) ∧
    (returned true r s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 37).take 7 = ["ודוקא", "צורבא", "מדרבנן", "אבל", "איניש", "דעלמא", "לא"]) ∧
    (returned false true false = false ∧ returned false true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LostBillOfDivorceInTheStudyHall
