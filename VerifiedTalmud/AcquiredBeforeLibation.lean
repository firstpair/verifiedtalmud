import VerifiedTalmud.Catalog
/-! 71b:1–6. The flag says whether the gentile acquired the wine before touching it. Wine backed up at the mouth becomes forbidden before it is acquired. -/
namespace Talmud.AcquiredBeforeLibation
open Catalog

def paragraph1 : List String := ["מדמשכה", "עובד", "כוכבים", "קנייה", "יין", "נסך", "לא", "הוי", "עד", "דנגע", "ביה"]
def paragraph2 : List String := ["אי", "דקא", "כייל", "ורמי", "למנא", "דישראל", "ה\"נ", "לא", "צריכא", "דקא", "כייל", "ורמי", "למנא", "דעובד", "כוכבים"]
def paragraph3 : List String := ["סוף", "סוף", "כי", "מטא", "לאוירא", "דמנא", "קנייה", "יין", "נסך", "לא", "הוי", "עד", "דמטי", "לארעיתיה", "דמנא", "ש\"מ", "נצוק", "חבור"]
def paragraph4 : List String := ["לא", "אי", "דנקיט", "ליה", "עובד", "כוכבים", "לכלי", "בידיה", "ה\"נ", "לא", "צריכא", "דמנח", "אארעא"]
def paragraph5 : List String := ["ותיקני", "ליה", "כליו", "שמעת", "מינה", "כליו", "של", "לוקח", "ברשות", "מוכר", "לא", "קנה", "לוקח"]
def paragraph6 : List String := ["לא", "לעולם", "אימא", "לך", "קנה", "לוקח", "והכא", "במאי", "עסקינן", "כגון", "דאיכא", "עכבת", "יין", "אפומיה", "דכוזנתא", "דקמא", "קמא", "אינסיך", "ליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayTakePayment2255 (acquiredBeforeTouch : Bool) := acquiredBeforeTouch

theorem textualCase  :
    ((words.drop 0).take 11 = ["מדמשכה", "עובד", "כוכבים", "קנייה", "יין", "נסך", "לא", "הוי", "עד", "דנגע", "ביה"]) ∧
    (mayTakePayment2255 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 79).take 10 = ["כגון", "דאיכא", "עכבת", "יין", "אפומיה", "דכוזנתא", "דקמא", "קמא", "אינסיך", "ליה"]) ∧
    (mayTakePayment2255 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquiredBeforeLibation
