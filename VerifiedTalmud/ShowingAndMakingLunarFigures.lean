import VerifiedTalmud.Catalog
/-! 43a:11–12. Model a determinate choice between two distinct lunar diagrams shown by Rabban Gamliel. No rule about testimony is inferred. Assume the depicted moon belongs to the cited class. Distinguish the act of making from showing an existing diagram. -/
namespace Talmud.ShowingAndMakingLunarFigures
open Catalog

def paragraph11 : List String := ["תנן", "התם", "דמות", "צורות", "לבנות", "היה", "לו", "לר\"ג", "בעלייתו", "בטבלא", "בכותל", "שבהן", "מראה", "את", "ההדיוטות", "ואומר", "להן", "כזה", "ראיתם", "או", "כזה", "ראיתם"]
def paragraph12 : List String := ["ומי", "שרי", "והכתיב", "(שמות", "כ,", "כג)", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשי", "המשמשים", "לפני"]

def words : List String := paragraph11 ++ paragraph12
abbrev matchesDiagram (first second : Bool) := first != second
abbrev objection (made attendant : Bool) := made && attendant

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 7).take 1 = ["לר\"ג"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 2).take 6 = ["דמות", "צורות", "לבנות", "היה", "לו", "לר\"ג"] ∧
     (words.drop 17).take 5 = ["כזה", "ראיתם", "או", "כזה", "ראיתם"]) ∧
    (matchesDiagram a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 28).take 9 = ["לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשי", "המשמשים", "לפני"]) ∧
    (objection m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ShowingAndMakingLunarFigures
