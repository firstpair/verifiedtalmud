import VerifiedTalmud.Catalog
/-! 39b:6–8. Assume the available route can be performed now and the alternative would require waiting. Use the intention characteristic of each period in the cited Mishnah and compare availability of both routes. -/
namespace Talmud.PrecedenceWithoutPostponement
open Catalog

def paragraph6 : List String := ["ת\"ש", "תלה", "בגדול", "עד", "שיבא", "ממדינת", "הים", "אין", "שומעין", "לו", "ואי", "ס\"ד", "חליצת", "גדול", "עדיפא", "אמאי", "אין", "שומעין", "לו", "נינטר", "דלמא", "אתי", "וחליץ"]
def paragraph7 : List String := ["ולטעמיך", "בקטן", "עד", "שיגדיל", "אין", "שומעין", "לו", "אמאי", "נינטר", "דלמא", "גדיל", "ומייבם", "(אי", "נמי", "אתי", "איהו", "ומייבמה)", "אלא", "כל", "שהויי", "מצוה", "לא", "שהינן"]
def paragraph8 : List String := ["תנן", "התם", "מצות", "יבום", "קודמת", "למצות", "חליצה", "בראשונה", "שהיו", "מתכוונין", "לשם", "מצוה", "עכשיו", "שאין", "מתכוונין", "לשם", "מצוה", "אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev preferMarriage (properIntent : Bool) := properIntent
abbrev chooseNow (properIntent marriageHere releaseHere : Bool) := marriageHere && (preferMarriage properIntent || !releaseHere)

theorem textualCase (i : Bool) :
    ((words.drop 1).take 6 = ["תלה", "בגדול", "עד", "שיבא", "ממדינת", "הים"] ∧
     (words.drop 40).take 6 = ["אלא", "כל", "שהויי", "מצוה", "לא", "שהינן"]) ∧
    (chooseNow i true false = true ∧ chooseNow i false true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m r : Bool) :
    ((words.drop 53).take 5 = ["בראשונה", "שהיו", "מתכוונין", "לשם", "מצוה"] ∧
     (words.drop 58).take 5 = ["עכשיו", "שאין", "מתכוונין", "לשם", "מצוה"]) ∧
    (chooseNow true m r ≠ chooseNow false m r ↔ m = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.PrecedenceWithoutPostponement
