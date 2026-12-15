import VerifiedTalmud.Catalog
/-! 23b:6–8. Represent each case by male subject and defecation, in that order. Number the urination case second. Keep defecation common to both and distinguish the subjects instead. -/
namespace Talmud.ReassigningTheTwoBaraitot
open Catalog

def paragraph6 : List String := ["מאי", "לאו", "אידי", "ואידי", "באיש", "ולא", "קשיא", "כאן", "לגדולים", "כאן", "לקטנים"]
def paragraph7 : List String := ["ותסברא", "אי", "בקטנים", "לאחריו", "טפח", "למה", "לי", "אלא", "אידי", "ואידי", "בגדולים", "ולא", "קשיא", "הא", "באיש", "הא", "באשה"]
def paragraph8 : List String := ["אי", "הכי", "הא", "דקתני", "עלה", "זהו", "ק\"ו", "שאין", "עליו", "תשובה", "מאי", "אין", "עליו", "תשובה", "דרכא", "דמילתא", "הכי", "איתא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstProposal (second : Bool) := (true, !second)
abbrev revised (second : Bool) := (!second, true)

theorem textualCase (b : Bool) :
    ((words.drop 2).take 3 = ["אידי", "ואידי", "באיש"] ∧
     (words.drop 7).take 4 = ["כאן", "לגדולים", "כאן", "לקטנים"]) ∧
    ((firstProposal b).1 = (firstProposal (!b)).1 ∧ (firstProposal b).2 ≠ (firstProposal (!b)).2) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 12).take 6 = ["אי", "בקטנים", "לאחריו", "טפח", "למה", "לי"] ∧
     (words.drop 18).take 10 = ["אלא", "אידי", "ואידי", "בגדולים", "ולא", "קשיא", "הא", "באיש", "הא", "באשה"]) ∧
    ((revised b).2 = true ∧ (revised b).1 ≠ (revised (!b)).1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ReassigningTheTwoBaraitot
