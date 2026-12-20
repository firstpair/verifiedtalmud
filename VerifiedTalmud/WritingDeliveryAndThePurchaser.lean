import VerifiedTalmud.Catalog
/-! 19a:4, 19a:7–8, 19a:9. Use writing as the date of resolved intent in the example. Compare termination of the husband’s right to the produce then or upon delivery, with delivery no earlier than writing. A purchaser can explain the return as clearing the woman’s marital status. That independent purpose leaves delivery time open for a later monetary challenge. A purchaser who thinks collection is the sole reason for return may assume the court already checked priority. The proposed later demand for evidence then never arises. -/
namespace Talmud.WritingDeliveryAndThePurchaser
open Catalog

def paragraph4 : List String := ["הניחא", "למ\"ד", "כיון", "שנתן", "עיניו", "לגרשה", "שוב", "אין", "לבעל", "פירות", "שפיר", "אלא", "למ\"ד", "יש", "לבעל", "פירות", "עד", "שעת", "נתינה", "מאי", "איכא", "למימר"]
def paragraph7 : List String := ["התם", "נמי", "ליהדר", "וכי", "אתי", "למטרף", "נימא", "ליה", "אייתי", "ראיה", "אימת", "מטא", "שטר", "חוב", "לידך"]
def paragraph8 : List String := ["אמרי", "הכא", "גבי", "גט", "אשה", "אתי", "לוקח", "ותבעה", "אמר", "האי", "דהדרוה", "ניהלה", "רבנן", "לגיטא", "משום", "דלא", "תעגין", "ותיתיב", "השתא", "דקא", "אתיא", "למטרף", "תיזל", "ותיתי", "ראיה", "אימת", "מטא", "גיטא", "לידה"]
def paragraph9 : List String := ["הכא", "גבי", "שטר", "חוב", "לא", "אתי", "לוקח", "ותבע", "מדאהדרוה", "ניהליה", "רבנן", "לשטר", "חוב", "פשיטא", "למאי", "הלכתא", "אהדרוה", "ניהליה", "למטרף", "הוא", "שמע", "מינה", "קמו", "רבנן", "במילתא", "ומקמי", "דידי", "מטא", "שטרא", "לידיה:"]
def context19ap3 : List String := ["בזמן", "שהבעל", "מודה", "מיהא", "יחזיר", "לאשה", "וליחוש", "שמא", "כתב", "ליתן", "בניסן", "ולא", "נתן", "לה", "עד", "תשרי", "(מתני'", "בבא", "בתרא", "קסז", "א)", "ואזל", "בעל", "זבין", "פירי", "מניסן", "ועד", "תשרי", "ומפקא", "לגיטא", "דכתב", "בניסן", "ואתיא", "למטרף", "לקוחות", "שלא", "כדין"]
def context19ap5 : List String := ["כי", "אתיא", "למטרף", "אמרינן", "לה", "אייתי", "ראיה", "אימת", "מטא", "גיטא", "לידך"]
def context19ap6 : List String := ["ומאי", "שנא", "משטרי", "חוב", "דתנן", "מצא", "שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר", "ואוקימנא", "כשחייב", "מודה", "ומשום", "שמא", "כתב", "ללוות", "בניסן", "ולא", "לוה", "עד", "תשרי", "וקא", "טריף", "לקוחות", "שלא", "כדין"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph8 ++ paragraph9

def maySell (untilDelivery : Bool) (writing receipt sale : Nat) :=
  sale < if untilDelivery then receipt else writing
def willObject (nonFinancialReason assumesChecked : Bool) :=
  nonFinancialReason || !assumesChecked

theorem fruit (w received sold : Nat) :
    ((context19ap3.drop 7).take 9 = ["שמא", "כתב", "ליתן", "בניסן", "ולא", "נתן", "לה", "עד", "תשרי"] ∧
     (words.drop 2).take 8 = ["כיון", "שנתן", "עיניו", "לגרשה", "שוב", "אין", "לבעל", "פירות"] ∧
     (words.drop 13).take 6 = ["יש", "לבעל", "פירות", "עד", "שעת", "נתינה"]) ∧
    (w ≤ received → ((maySell true w received sold ∧ ¬ maySell false w received sold) ↔ w ≤ sold ∧ sold < received)) := by
  refine ⟨by decide, ?_⟩
  simp [maySell] <;> omega

theorem divorce (assumed : Bool) :
    ((context19ap5.drop 5).take 6 = ["אייתי", "ראיה", "אימת", "מטא", "גיטא", "לידך"] ∧
     (words.drop 30).take 7 = ["אייתי", "ראיה", "אימת", "מטא", "שטר", "חוב", "לידך"] ∧
     (words.drop 51).take 4 = ["משום", "דלא", "תעגין", "ותיתיב"]) ∧
    (willObject true assumed = true ∧ (willObject true assumed ≠ willObject false assumed ↔ assumed = true)) := by
  refine ⟨by decide, ?_⟩
  cases assumed <;> decide

theorem debt :
    ((context19ap6.drop 6).take 9 = ["שטרי", "חוב", "אם", "יש", "בהן", "אחריות", "נכסים", "לא", "יחזיר"] ∧
     (words.drop 66).take 8 = ["הכא", "גבי", "שטר", "חוב", "לא", "אתי", "לוקח", "ותבע"] ∧
     (words.drop 84).take 2 = ["למטרף", "הוא"]) ∧
    (willObject false true = false ∧ willObject true true = true ∧ willObject false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WritingDeliveryAndThePurchaser
