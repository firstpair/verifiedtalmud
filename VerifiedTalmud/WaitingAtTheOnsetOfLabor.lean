import VerifiedTalmud.Catalog
/-! 7a:11–12. Model the stated legal distinction at onset of labor. Exclude the rejected property argument. Hold the asserted financial interest fixed and compare the suggestion to the reported rule. -/
namespace Talmud.WaitingAtTheOnsetOfLabor
open Catalog

def paragraph11 : List String := ["מתני׳", "האשה", "שיצאה", "ליהרג", "אין", "ממתינין", "לה", "עד", "שתלד", "האשה", "שישבה", "על", "המשבר", "ממתינין", "לה", "עד", "שתלד", "האשה", "שנהרגה", "נהנין", "בשערה", "בהמה", "שנהרגה", "אסורה", "בהנאה:"]
def paragraph12 : List String := ["גמ׳", "פשיטא", "גופה", "היא", "איצטריך", "ס\"ד", "אמינא", "הואיל", "וכתיב", "(שמות", "כא,", "כב)", "כאשר", "ישית", "עליו", "בעל", "האשה", "ממונא", "דבעל", "הוא", "ולא", "ליפסדיה", "מיניה", "קמ\"ל"]

def words : List String := paragraph11 ++ paragraph12
abbrev delay (labor propertyClaim acceptClaim : Bool) := labor || (propertyClaim && acceptClaim)

theorem textualCase (l p : Bool) :
    ((words.drop 4).take 5 = ["אין", "ממתינין", "לה", "עד", "שתלד"] ∧
     (words.drop 9).take 8 = ["האשה", "שישבה", "על", "המשבר", "ממתינין", "לה", "עד", "שתלד"]) ∧
    (delay l p false = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

theorem consequence (l : Bool) :
    ((words.drop 37).take 5 = ["כאשר", "ישית", "עליו", "בעל", "האשה"] ∧
     (words.drop 42).take 7 = ["ממונא", "דבעל", "הוא", "ולא", "ליפסדיה", "מיניה", "קמ\"ל"]) ∧
    (delay l true true ≠ delay l true false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WaitingAtTheOnsetOfLabor
