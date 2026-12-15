import VerifiedTalmud.Catalog
/-! 6b:1–2. Record control of earnings first and complete release second. The question leaves both interpretations open. Restrict the alternatives to the two readings of the words addressed to the wife. -/
namespace Talmud.ForYourselfAndTheScopeOfRelease
open Catalog

def paragraph1 : List String := ["לא", "אמר", "ולא", "כלום", "אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"]
def paragraph2 : List String := ["אמר", "לה", "לאשתו", "הרי", "את", "לעצמך", "מהו", "מי", "אמרינן", "למלאכה", "קאמר", "לה", "או", "דילמא", "לגמרי", "קאמר", "לה"]

def words : List String := paragraph1 ++ paragraph2
inductive Reading where | earnings | complete deriving DecidableEq
abbrev rights (r : Reading) := (true,r == .complete)

theorem textualCase  :
    ((words.drop 19).take 4 = ["הרי", "את", "לעצמך", "מהו"] ∧
     (words.drop 25).take 8 = ["למלאכה", "קאמר", "לה", "או", "דילמא", "לגמרי", "קאמר", "לה"]) ∧
    ((rights .earnings).1 = (rights .complete).1 ∧ rights .earnings ≠ rights .complete) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Reading) :
    ((words.drop 28).take 5 = ["או", "דילמא", "לגמרי", "קאמר", "לה"]) ∧
    ((rights r).2 = true ↔ r = .complete) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ForYourselfAndTheScopeOfRelease
