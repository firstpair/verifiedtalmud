import VerifiedTalmud.Catalog
/-! 31b:4–5. The first flag marks leaven of a Jew held as a pledge by a gentile, the second that the gentile said it would be his “from now”. Only then did the gentile acquire it, so it is permitted. The first flag marks bread a gentile deposited with a Jew, the second the words “it is yours from now”. Without them the Jew does not transgress; with them he does. -/
namespace Talmud.LeavenPledgedFromNow
open Catalog

def paragraph4 : List String := ["תנן", "נכרי", "שהלוה", "ישראל", "על", "חמצו", "אחר", "הפסח", "מותר", "בהנאה", "נהי", "נמי", "דהרהינו", "אצלו", "הא", "אמרת", "נכרי", "מישראל", "לא", "קני", "לא", "קשיא", "הא", "דאמר", "ליה", "מעכשיו", "הא", "דלא", "אמר", "ליה", "מעכשיו"]
def paragraph5 : List String := ["ומנא", "תימרא", "דשני", "ליה", "בין", "היכא", "דאמר", "מעכשיו", "ובין", "היכא", "דלא", "אמר", "מעכשיו", "דתניא", "נכרי", "שהרהין", "פת", "פורני", "אצל", "ישראל", "אינו", "עובר", "ואם", "אמר", "לו", "הגעתיך", "עובר", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אלא", "לאו", "שמע", "מינה", "שאני", "היכא", "דא\"ל", "מעכשיו", "להיכא", "דלא", "אמר", "ליה", "מעכשיו", "שמע", "מינה"]

def words : List String := paragraph4 ++ paragraph5
abbrev permittedAfter (jewsLeaven fromNow : Bool) : Bool := !jewsLeaven || fromNow
abbrev transgresses (heldByJew fromNow : Bool) : Bool := heldByJew && fromNow

theorem textualCase (f : Bool) :
    ((words.drop 22).take 9 = ["הא", "דאמר", "ליה", "מעכשיו", "הא", "דלא", "אמר", "ליה", "מעכשיו"]) ∧
    (permittedAfter true f = f ∧ permittedAfter false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 53).take 5 = ["ואם", "אמר", "לו", "הגעתיך", "עובר"]) ∧
    (transgresses true f = f ∧ transgresses false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeavenPledgedFromNow
