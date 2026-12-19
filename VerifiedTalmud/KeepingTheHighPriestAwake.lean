import VerifiedTalmud.Catalog
/-! 19b:11. Young priests snap fingers. The time of slaughter. -/
namespace Talmud.KeepingTheHighPriestAwake
open Catalog

def words : List String := ["מתני׳", "בקש", "להתנמנם", "פרחי", "כהונה", "מכין", "לפניו", "באצבע", "צרדא", "ואומרים", "לו", "אישי", "כ\"ג", "עמוד", "והפג", "אחת", "על", "הרצפה", "ומעסיקין", "אותו", "עד", "שיגיע", "זמן", "השחיטה"]

abbrev awake3674 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 8 = ["בקש", "להתנמנם", "פרחי", "כהונה", "מכין", "לפניו", "באצבע", "צרדא"]) ∧
    (awake3674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 6 = ["ומעסיקין", "אותו", "עד", "שיגיע", "זמן", "השחיטה"]) ∧
    (awake3674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeepingTheHighPriestAwake
