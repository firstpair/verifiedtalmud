import VerifiedTalmud.Catalog
/-! 27b:11–13. The first flag marks a room found locked, the second a danger in waiting. A locked room shows someone is inside, so one waits; Rabbi Abba is cited by abbreviation and not linked. He feared that holding back would endanger Rabbi Abba, as Rabban Shimon ben Gamliel taught that holding back brings disease. -/
namespace Talmud.SafraAtTheLockedDoor
open Catalog

def paragraph11 : List String := ["והנרות", "דולקין", "מכאן", "ומכאן", "כו':", "רב", "ספרא", "הוה", "יתיב", "בבית", "הכסא", "אתא", "ר'", "אבא", "נחר", "ליה", "א\"ל", "ליעול", "מר"]
def paragraph12 : List String := ["בתר", "דנפיק", "א\"ל", "ר'", "אבא", "ע\"כ", "לא", "סליקת", "לשעיר", "גמרת", "מילי", "דשעיר", "לאו", "הכי", "תנן", "מצאו", "נעול", "בידוע", "שיש", "שם", "אדם", "למימרא", "דלא", "מיבעי", "ליה", "למיעל"]
def paragraph13 : List String := ["ורב", "ספרא", "סבר", "דלמא", "מסוכן", "הוא", "כדתני'", "רשב\"ג", "אומר", "עמוד", "החוזר", "מביא", "את", "האדם", "לידי", "הדרוקן", "סילון", "החוזר", "מביא", "את", "האדם", "לידי", "ירקון"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev shouldEnter (foundLocked dangerToWait : Bool) := !foundLocked || dangerToWait

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 5).take 3 = ["רב", "ספרא", "הוה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 34).take 6 = ["מצאו", "נעול", "בידוע", "שיש", "שם", "אדם"]) ∧
    (shouldEnter false d = true ∧ shouldEnter true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 45).take 6 = ["ורב", "ספרא", "סבר", "דלמא", "מסוכן", "הוא"]) ∧
    (shouldEnter l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SafraAtTheLockedDoor
