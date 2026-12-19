import VerifiedTalmud.Catalog
/-! 60b:13–22. Separate certainty from doubt when there may be two hundred zuz. On a promise to show one’s own funds, money held for business fails ownership. A time limit is also binding in the corresponding promise to give. Land can remain doubtful despite its publicity. In the specified-place and showing clauses neither transport nor tenancy substitutes for compliance. The next comparison introduces a distinct measurement question, with the ten-handbreadth cutoff here applied only to consecration. -/
namespace Talmud.TheExactTermsOfABetrothal
open Catalog

def paragraph13 : List String := ["על", "מנת", "שאתן", "לך", "מכאן", "וכו'", "פשיטא", "מהו", "דתימא", "לאו", "תנאה", "הוא", "ולזרוזיה", "קאמר", "קמ\"ל"]
def paragraph14 : List String := ["על", "מנת", "שיש", "לי", "מאתים", "זוז", "וכו'", "וניחוש", "שמא", "יש", "לו", "ועוד", "תניא", "חיישינן", "שמא", "יש", "לו"]
def paragraph15 : List String := ["לא", "קשיא", "הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]
def paragraph16 : List String := ["ע\"מ", "שאראך", "מאתים", "זוז", "וכו'", "תנא", "לא", "נתכונה", "אלא", "לראות", "משלו", "ואם", "הראה", "לה", "על", "השלחן", "אינה", "מקודשת", "פשיטא", "לא", "צריכא", "דאע\"ג", "דנקט", "דמי", "בעיסקא"]
def paragraph17 : List String := ["מתני׳", "על", "מנת", "שיש", "לי", "בית", "כור", "עפר", "הרי", "זו", "מקודשת", "ויש", "לו", "על", "מנת", "שיש", "לי", "במקום", "פלוני", "אם", "יש", "לו", "באותו", "מקום", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "על", "מנת", "שאראך", "בית", "כור", "עפר", "הרי", "זו", "מקודשת", "ויראנה", "ואם", "הראה", "בבקעה", "אינה", "מקודשת"]
def paragraph18 : List String := ["גמ׳", "וניחוש", "שמא", "יש", "לו", "ועוד", "תניא", "חיישינן", "שמא", "יש", "לו", "ל\"ק", "הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"]
def paragraph19 : List String := ["למה", "לי", "למיתנא", "גבי", "ארעא", "ולמה", "לי", "למיתנא", "גבי", "זוזי", "צריכא", "דאי", "אשמעינן", "גבי", "זוזי", "משום", "דעבידי", "אינשי", "דמצנעי", "אבל", "ארעא", "אימא", "אי", "דאית", "ליה", "ארעא", "קלא", "אית", "ליה", "קמ\"ל"]
def paragraph20 : List String := ["על", "מנת", "שיש", "לי", "במקום", "פלוני", "אם", "יש", "לו", "וכו'", "פשיטא", "מהו", "דתימא", "אמר", "לה", "מאי", "נפקא", "לך", "מינה", "אנא", "טרחנא", "ומייתינא", "קמשמע", "לן"]
def paragraph21 : List String := ["על", "מנת", "שאראך", "בית", "כור", "עפר", "תאנא", "לא", "נתכוונה", "זו", "אלא", "לראות", "משלו", "ואם", "הראה", "בבקעה", "אינה", "מקודשת", "פשיטא", "לא", "צריכא", "דנקיט", "בדיסתורא"]
def paragraph22 : List String := ["גבי", "הקדש", "תנן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
def context61ap1 : List String := ["המקדיש", "שדהו", "בשעת", "היובל", "נותן", "בזרע", "חומר", "שעורים", "חמשים", "שקל", "כסף", "היו", "נקעים", "עמוקים", "עשרה", "טפחים", "או", "סלעים", "גבוהים", "עשרה", "טפחים", "אין", "נמדדין", "עמה", "פחות", "מכאן", "נמדדין", "עמה"]
def property (known possible : Bool) := (known, !known && possible)
def shown (owned placeMatches inTime : Bool) := owned && placeMatches && inTime
def counted (height : Nat) := decide (height < 10)

theorem textualCase (p t : Bool) :
    ((words.drop 9).take 5 = ["לאו", "תנאה", "הוא", "ולזרוזיה", "קאמר"] ∧
     (words.drop 22).take 4 = ["וניחוש", "שמא", "יש", "לו"] ∧
     (words.drop 34).take 6 = ["הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"] ∧
     (words.drop 61).take 4 = ["דאע\"ג", "דנקט", "דמי", "בעיסקא"]) ∧
    ((property false p).2 = p ∧ shown false true t = false ∧ shown true true t = t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p o k : Bool) (h : Nat) :
    ((words.drop 66).take 7 = ["על", "מנת", "שיש", "לי", "בית", "כור", "עפר"] ∧
     (words.drop 121).take 6 = ["הא", "בקידושי", "ודאי", "הא", "בקידושי", "ספק"] ∧
     (words.drop 152).take 4 = ["ארעא", "קלא", "אית", "ליה"] ∧
     (words.drop 176).take 3 = ["אנא", "טרחנא", "ומייתינא"] ∧
     (words.drop 202).take 2 = ["דנקיט", "בדיסתורא"] ∧
     (words.drop 204).take 3 = ["גבי", "הקדש", "תנן"]) ∧
    (((context61ap1.drop 11).take 17 = ["היו", "נקעים", "עמוקים", "עשרה", "טפחים", "או", "סלעים", "גבוהים", "עשרה", "טפחים", "אין", "נמדדין", "עמה", "פחות", "מכאן", "נמדדין", "עמה"]) ∧ ((property false p).2 = p ∧ (shown o k true = true ↔ o = true ∧ k = true) ∧ (counted h = false ↔ 10 ≤ h))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [property, shown, counted]

end Talmud.TheExactTermsOfABetrothal
