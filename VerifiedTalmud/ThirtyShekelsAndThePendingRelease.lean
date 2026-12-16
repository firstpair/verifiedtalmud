import VerifiedTalmud.Catalog
/-! 42b:6–7. The question is whether the missing document preserves the master’s status for this penalty. The two alternatives differ by the full thirty shekels. In this model the labor right suffices on either reading. Only a pending release without labor makes the disputed interpretation decisive. The passage leaves the dilemma open. -/
namespace Talmud.ThirtyShekelsAndThePendingRelease
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "מעוכב", "גט", "שחרור", "יש", "לו", "קנס", "או", "אין", "לו", "קנס"]
def paragraph7 : List String := ["(שמות", "כא,", "לב)", "כסף", "שלשים", "שקלים", "יתן", "לאדוניו", "אמר", "רחמנא", "והאי", "לאו", "אדון", "הוא", "או", "דלמא", "כיון", "דמחוסר", "גט", "שחרור", "אדון", "קרינא", "ביה"]

def words : List String := paragraph6 ++ paragraph7
abbrev penalty122 (labor pending counts : Bool) := if labor || (pending && counts) then 30 else 0

theorem textualCase  :
    ((words.drop 2).take 10 = ["מעוכב", "גט", "שחרור", "יש", "לו", "קנס", "או", "אין", "לו", "קנס"] ∧
     (words.drop 15).take 5 = ["כסף", "שלשים", "שקלים", "יתן", "לאדוניו"]) ∧
    (penalty122 false true true - penalty122 false true false = 30) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l p : Bool) :
    ((words.drop 22).take 4 = ["והאי", "לאו", "אדון", "הוא"] ∧
     (words.drop 28).take 7 = ["כיון", "דמחוסר", "גט", "שחרור", "אדון", "קרינא", "ביה"]) ∧
    (penalty122 l p true ≠ penalty122 l p false ↔ l = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.ThirtyShekelsAndThePendingRelease
