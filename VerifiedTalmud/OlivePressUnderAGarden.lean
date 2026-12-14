import VerifiedTalmud.Catalog
/-! 117b:14–15. The garden owner goes down and sows below until the owner of the press builds arches. The flags mark the collapse and the arches. If the court gave him time and it fell within that time he is exempt; after the time he is liable; without a set time he is exempt. -/
namespace Talmud.OlivePressUnderAGarden
open Catalog

def paragraph14 : List String := ["מתני׳", "וכן", "בית", "הבד", "שהוא", "בנוי", "בסלע", "וגינה", "אחת", "על", "גביו", "ונפחת", "הרי", "בעל", "הגינה", "יורד", "וזורע", "למטה", "עד", "שיעשה", "לבית", "בדו", "כיפין"]
def paragraph15 : List String := ["הכותל", "והאילן", "שנפלו", "לרשות", "הרבים", "והזיקו", "פטור", "מלשלם", "נתנו", "לו", "זמן", "לקוץ", "את", "האילן", "ולסתור", "את", "הכותל", "ונפלו", "בתוך", "הזמן", "פטור", "לאחר", "הזמן", "חייב"]

def words : List String := paragraph14 ++ paragraph15
abbrev sowsBelow (roofCollapsed archesBuilt : Bool) : Bool := roofCollapsed && !archesBuilt
abbrev liable (timeGiven withinTime : Bool) : Bool := timeGiven && !withinTime

theorem textualCase (c : Bool) :
    ((words.drop 12).take 11 = ["הרי", "בעל", "הגינה", "יורד", "וזורע", "למטה", "עד", "שיעשה", "לבית", "בדו", "כיפין"]) ∧
    (sowsBelow true false = true ∧ sowsBelow c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    ((words.drop 40).take 7 = ["ונפלו", "בתוך", "הזמן", "פטור", "לאחר", "הזמן", "חייב"]) ∧
    (liable true true = false ∧ liable true false = true ∧ liable false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OlivePressUnderAGarden
