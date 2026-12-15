import VerifiedTalmud.Catalog
/-! 48a:1–3. The first flag marks coercion, the second that he says “I want”. They compel him until he says he wants to, which satisfies “according to his will”. The first flag marks a sale under duress, the second that the seller resolved to transfer. Because of the duress he resolves to transfer it, so the sale stands. -/
namespace Talmud.CompelledUntilHeSaysIWant
open Catalog

def paragraph1 : List String := ["(ויקרא", "א,", "ג)", "יקריב", "אותו", "מלמד", "שכופין", "אותו", "יכול", "בעל", "כרחו", "תלמוד", "לומר", "לרצונו", "הא", "כיצד", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]
def paragraph2 : List String := ["ודלמא", "שאני", "התם", "דניחא", "ליה", "דתיהוי", "ליה", "כפרה", "ואלא", "מסיפא", "וכן", "אתה", "אומר", "בגיטי", "נשים", "כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]
def paragraph3 : List String := ["ודלמא", "שאני", "התם", "דמצוה", "לשמוע", "דברי", "חכמים", "אלא", "סברא", "הוא", "אגב", "אונסיה", "גמר", "ומקנה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev compelledUntil (coerced saysWilling : Bool) : Bool := !coerced || saysWilling
abbrev saleValid (underDuress resolved : Bool) : Bool := !underDuress || resolved

theorem textualCase (w : Bool) :
    ((words.drop 16).take 6 = ["כופין", "אותו", "עד", "שיאמר", "רוצה", "אני"]) ∧
    (compelledUntil true w = w ∧ compelledUntil false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    ((words.drop 53).take 4 = ["אגב", "אונסיה", "גמר", "ומקנה"]) ∧
    (saleValid true r = r ∧ saleValid false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CompelledUntilHeSaysIWant
