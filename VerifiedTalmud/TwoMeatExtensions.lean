import VerifiedTalmud.Catalog
/-! 24b:2–3. Encode the opening clause as covering both nonfood items. Allow either the closing clause or the alternative verse for the portions. Compare the same three items before and after removing the closing clause. The result concerns this list alone. -/
namespace Talmud.TwoMeatExtensions
open Catalog

def paragraph2 : List String := ["(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע", "בכל", "טמא", "לא", "יאכל", "דרישי'", "למה", "לי", "לרבות", "עצים", "ולבונה", "והבשר", "כל", "טהור", "יאכל", "בשר", "דסיפיה", "למה", "לי", "לרבות", "אימורין"]
def paragraph3 : List String := ["אימורין", "מהתם", "נפקא", "דתניא", "(ויקרא", "ז,", "כ)", "והנפש", "אשר", "תאכל", "בשר", "מזבח", "השלמים", "אשר", "לה'", "לרבות", "את", "האימורין"]

def words : List String := paragraph2 ++ paragraph3
abbrev included (opening closing other : Bool) := (opening, opening, closing || other)

theorem textualCase (a b c : Bool) :
    ((words.drop 13).take 3 = ["לרבות", "עצים", "ולבונה"] ∧
     (words.drop 24).take 2 = ["לרבות", "אימורין"]) ∧
    (included a b c = (true,true,true) ↔ a = true ∧ (b = true ∨ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a c : Bool) :
    ((words.drop 26).take 3 = ["אימורין", "מהתם", "נפקא"]) ∧
    (included a true c = included a false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.TwoMeatExtensions
