import VerifiedTalmud.Catalog
/-! 19b:12–14. Combine priest and cemetery as one condition, and elder and dignity as another. Track only the proposed inference from the monetary passage. -/
namespace Talmud.DisregardingLostPropertyAndScope
open Catalog

def paragraph12 : List String := ["ת\"ש", "(דברים", "כב,", "א)", "והתעלמת", "מהם", "פעמים", "שאתה", "מתעלם", "מהם", "ופעמים", "שאין", "אתה", "מתעלם", "מהם"]
def paragraph13 : List String := ["הא", "כיצד", "אם", "היה", "כהן", "והיא", "בבית", "הקברות", "או", "היה", "זקן", "ואינה", "לפי", "כבודו", "או", "שהיתה", "מלאכתו", "מרובה", "משל", "חברו", "לכך", "נאמר", "והתעלמת", "אמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'"]
def paragraph14 : List String := ["שאני", "התם", "דכתיב", "והתעלמת", "מהם", "וליגמר", "מינה", "איסורא", "מממונא", "לא", "ילפינן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev exceptionApplies (priestAtGrave dignity greaterLoss : Bool) := priestAtGrave || dignity || greaterLoss
abbrev inferredLeave (monetary exceptionFound : Bool) := monetary && exceptionFound

theorem textualCase (p d l : Bool) :
    ((words.drop 17).take 18 = ["אם", "היה", "כהן", "והיא", "בבית", "הקברות", "או", "היה", "זקן", "ואינה", "לפי", "כבודו", "או", "שהיתה", "מלאכתו", "מרובה", "משל", "חברו"]) ∧
    (exceptionApplies p d l = false ↔ p = false ∧ d = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> cases l <;> decide

theorem consequence (d : Bool) :
    ((words.drop 48).take 5 = ["שאני", "התם", "דכתיב", "והתעלמת", "מהם"] ∧
     (words.drop 55).take 4 = ["איסורא", "מממונא", "לא", "ילפינן"]) ∧
    (inferredLeave false (exceptionApplies false d false) = false ∧ inferredLeave true (exceptionApplies false d false) = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DisregardingLostPropertyAndScope
