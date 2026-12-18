import VerifiedTalmud.Catalog
/-! 70a:9. Compare the general text with the exception for ahilu. This is a reading of an ancient account and makes no medical claim. Track only meal timing, spontaneous waking and subsequent sheet removal in the narrative. -/
namespace Talmud.TheExceptionalSequenceInTheAhiluAccount
open Catalog

def words : List String := ["כולהו", "שקייני", "אליבא", "ריקנא", "והאי", "בתר", "דאכל", "ושתי", "ועייל", "לבית", "הכסא", "ונפיק", "ומשי", "ידיה", "ומייתו", "ליה", "בונא", "דשתיתא", "דטלפחי", "ובונא", "דחמרא", "עתיקא", "וניגבלינהו", "בהדי", "הדדי", "וניכול", "וניכרוך", "בסדיניה", "וניגניה", "וליכא", "דנוקמיה", "עד", "דקאי", "מנפשיה", "וכי", "קאי", "לישקליה", "לסדיניה", "מיניה", "ואי", "לא", "הדר", "עילויה"]

abbrev timing1517 (exception fed : Bool) := exception == fed
abbrev sequence1517 (fed wokeAlone removed : Bool) := timing1517 true fed && wokeAlone && removed

theorem textualCase (f : Bool) :
    ((words.drop 0).take 8 = ["כולהו", "שקייני", "אליבא", "ריקנא", "והאי", "בתר", "דאכל", "ושתי"]) ∧
    (timing1517 false f ≠ timing1517 true f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w r : Bool) :
    ((words.drop 4).take 4 = ["והאי", "בתר", "דאכל", "ושתי"] ∧
     (words.drop 31).take 8 = ["עד", "דקאי", "מנפשיה", "וכי", "קאי", "לישקליה", "לסדיניה", "מיניה"]) ∧
    (sequence1517 true w r = true ↔ w = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.TheExceptionalSequenceInTheAhiluAccount
