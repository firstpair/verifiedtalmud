import VerifiedTalmud.Catalog
/-! 77b:14–15. Both use the hand analogy. The first takes proximity as the relevant feature, the second takes knowing control. Compare outcomes with the remaining requirements for receipt fixed. No physical attachment is required. -/
namespace Talmud.TwoWaysACourtyardResemblesAHand
open Catalog

def paragraph14 : List String := ["לא", "דכולי", "עלמא", "חצר", "משום", "ידה", "איתרבאי", "מר", "סבר", "כידה", "מה", "ידה", "בסמוכה", "אף", "חצרה", "בסמוכה"]
def paragraph15 : List String := ["ואידך", "אי", "מה", "ידה", "בדבוקה", "אף", "חצרה", "בדבוקה", "אלא", "כידה", "מה", "ידה", "משתמרת", "לדעתה", "אף", "חצרה", "המשתמרת", "לדעתה", "לאפוקי", "חצר", "המשתמרת", "שלא", "לדעתה"]

def words : List String := paragraph14 ++ paragraph15
abbrev passes (proximity near controlled : Bool) := if proximity then near else controlled

theorem textualCase (n c : Bool) :
    ((words.drop 1).take 6 = ["דכולי", "עלמא", "חצר", "משום", "ידה", "איתרבאי"] ∧
     (words.drop 13).take 3 = ["אף", "חצרה", "בסמוכה"]) ∧
    ((passes true n c = true ∧ passes false n c = false) ↔ n = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem consequence (n c : Bool) :
    ((words.drop 30).take 9 = ["אף", "חצרה", "המשתמרת", "לדעתה", "לאפוקי", "חצר", "המשתמרת", "שלא", "לדעתה"]) ∧
    (passes true n c = passes false n c ↔ n = c) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

end Talmud.TwoWaysACourtyardResemblesAHand
