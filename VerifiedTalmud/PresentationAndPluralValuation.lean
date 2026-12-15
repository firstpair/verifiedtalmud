import VerifiedTalmud.Catalog
/-! 4a:19–20. For one subject the stated comparison makes eligibility depend on being capable of presentation. Other criteria are held fixed. The plural includes the case of a hundred. The test assumes all subjects meet the other requirements. -/
namespace Talmud.PresentationAndPluralValuation
open Catalog

def paragraph19 : List String := ["אוציא", "את", "המת", "ולא", "אוציא", "את", "הגוסס", "ת\"ל", "(ויקרא", "כז,", "ח)", "והעמיד", "והעריך", "כל", "שישנו", "בהעמדה", "ישנו", "בהערכה", "וכל", "שאינו", "בהעמדה", "אינו", "בהערכה"]
def paragraph20 : List String := ["ד\"א", "נפשות", "אין", "לי", "אלא", "אחד", "שהעריך", "אחד", "אחד", "שהעריך", "מאה", "מנין", "ת\"ל", "נפשות", "דבר", "אחר", "נפשות"]

def words : List String := paragraph19 ++ paragraph20
abbrev eligible (presentable : Bool) (number : Nat) := presentable && decide (0 < number)

theorem textualCase (p : Bool) :
    ((words.drop 13).take 10 = ["כל", "שישנו", "בהעמדה", "ישנו", "בהערכה", "וכל", "שאינו", "בהעמדה", "אינו", "בהערכה"]) ∧
    (eligible p 1 = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 31).take 6 = ["אחד", "שהעריך", "מאה", "מנין", "ת\"ל", "נפשות"]) ∧
    (eligible true 1 = true ∧ eligible true 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresentationAndPluralValuation
