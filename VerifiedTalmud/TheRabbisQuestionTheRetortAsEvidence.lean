import VerifiedTalmud.Catalog
/-! 26a:7–8. The Rabbis offer an interpretation of the reply as bravado. A model allowing an insincere response admits a counterexample to the inference. Hold the utterance fixed. This compares evidentiary assumptions and makes no historical finding about the allegation. -/
namespace Talmud.TheRabbisQuestionTheRetortAsEvidence
open Catalog

def paragraph7 : List String := ["כי", "ההיא", "איתתא", "דאמרה", "לחברתה", "מולדא", "יהודייתא", "בת", "מולדא", "יהודייתא", "אמרה", "לה", "נפישין", "בישתא", "דההיא", "איתתא", "דקא", "משפילנא", "מינייהו", "דמא", "כי", "אופיא", "דנהרא"]
def paragraph8 : List String := ["ורבנן", "א\"ל", "לא", "היא", "במילתא", "בעלמא", "הוא", "דאוקימתה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev consistent (retort literal occurred : Bool) := !retort || !literal || occurred

theorem textualCase  :
    ((words.drop 0).take 5 = ["כי", "ההיא", "איתתא", "דאמרה", "לחברתה"] ∧
     (words.drop 23).take 8 = ["ורבנן", "א\"ל", "לא", "היא", "במילתא", "בעלמא", "הוא", "דאוקימתה:"]) ∧
    (consistent true false false ∧ ¬ consistent true true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 27).take 4 = ["במילתא", "בעלמא", "הוא", "דאוקימתה:"]) ∧
    (consistent true true a ≠ consistent true false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheRabbisQuestionTheRetortAsEvidence
