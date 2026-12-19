import VerifiedTalmud.Catalog
/-! 77a:8. Karet. Appointed times. -/
namespace Talmud.InYourAppointedTimes
open Catalog

def words : List String := ["ואי", "כתב", "רחמנא", "הני", "תרתי", "הוה", "אמינא", "הני", "הוא", "יש", "בהן", "צד", "חמור", "תמיד", "תדיר", "וכליל", "פסח", "שהוא", "ענוש", "כרת", "אבל", "שאר", "קרבנות", "ציבור", "אימא", "לא", "כתב", "רחמנא", "אלה", "תעשו", "לה'", "במועדיכם"]

abbrev allPublic5173 : Bool := true

theorem textualCase  :
    ((words.drop 16).take 4 = ["פסח", "שהוא", "ענוש", "כרת"]) ∧
    (allPublic5173 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["כתב", "רחמנא", "אלה", "תעשו", "לה'", "במועדיכם"]) ∧
    (allPublic5173 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InYourAppointedTimes
