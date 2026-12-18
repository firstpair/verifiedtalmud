import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 27b:11–13. The first flag marks a room found locked, the second a danger in waiting. A locked room shows someone is inside, so one waits. He feared that holding back would endanger Rabbi Abba, as Rabban Shimon ben Gamliel taught that holding back brings disease. -/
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


def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((paragraph11.drop 12).take 2 = ["ר'", "אבא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((paragraph13.drop 7).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (d : Bool) :
    (participant «rabbi-abba» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «rav-safra» = true ∧
     (words.drop 34).take 6 = ["מצאו", "נעול", "בידוע", "שיש", "שם", "אדם"]) ∧
    (shouldEnter false d = true ∧ shouldEnter true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (participant «rabbi-abba» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «rav-safra» = true ∧
     (words.drop 45).take 6 = ["ורב", "ספרא", "סבר", "דלמא", "מסוכן", "הוא"]) ∧
    (shouldEnter l true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SafraAtTheLockedDoor
