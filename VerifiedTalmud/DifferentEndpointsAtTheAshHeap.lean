import VerifiedTalmud.Catalog
/-! 9a:7–8. Begin after consecration. Assume dissolution of the flesh cannot precede arrival at the ash heap. Compare the bird burnt offering with the burned bulls and goats as one second class. -/
namespace Talmud.DifferentEndpointsAtTheAshHeap
open Catalog

def paragraph7 : List String := ["מתני׳", "עולת", "העוף", "מועלין", "בה", "משהוקדשה", "נמלקה", "הוכשרה", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה", "מיצה", "דמה", "חייבין", "עליו", "משום", "פיגול", "נותר", "וטמא", "ומועלין", "בה", "עד", "שתצא", "לבית", "הדשן"]
def paragraph8 : List String := ["פרים", "הנשרפים", "ושעירים", "הנשרפים", "מועלין", "בהן", "משהוקדשו", "נשחטו", "הוכשרו", "ליפסל", "בטבול", "יום", "ובמחוסר", "כפורים", "ובלינה", "הוזה", "דמן", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "ומועלין", "בהן", "בבית", "הדשן", "עד", "שיתיך", "הבשר"]

def words : List String := paragraph7 ++ paragraph8
abbrev misuse (bird arrived dissolved : Bool) := if bird then !arrived else !dissolved

theorem textualCase (a d : Bool) :
    ((words.drop 22).take 6 = ["ומועלין", "בה", "עד", "שתצא", "לבית", "הדשן"] ∧
     (words.drop 51).take 7 = ["ומועלין", "בהן", "בבית", "הדשן", "עד", "שיתיך", "הבשר"]) ∧
    ((d = true → a = true) → (misuse true a d ≠ misuse false a d ↔ a = true ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (b : Bool) :
    ((words.drop 28).take 7 = ["פרים", "הנשרפים", "ושעירים", "הנשרפים", "מועלין", "בהן", "משהוקדשו"] ∧
     (words.drop 55).take 3 = ["עד", "שיתיך", "הבשר"]) ∧
    (misuse b true false ≠ misuse b true true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DifferentEndpointsAtTheAshHeap
