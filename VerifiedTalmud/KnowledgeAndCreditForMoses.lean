import VerifiedTalmud.Catalog
/-! 19a:1. Compare imparting new information with eliciting acknowledgment of Moses. Known means prior knowledge of the event. Model only the explanatory force of the final reply, without deciding what the dead know. -/
namespace Talmud.KnowledgeAndCreditForMoses
open Catalog

def words : List String := ["ואי", "ס\"ד", "דלא", "ידעי", "כי", "אמר", "להו", "מאי", "הוי", "אלא", "מאי", "דידעי", "למה", "לי'", "למימר", "להו", "לאחזוקי", "ליה", "טיבותא", "למשה"]

abbrev purpose (known credit : Bool) := !known || credit
abbrev recipient := «moses»

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 19).take 1 = ["למשה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 9).take 7 = ["אלא", "מאי", "דידעי", "למה", "לי'", "למימר", "להו"] ∧
     (words.drop 16).take 4 = ["לאחזוקי", "ליה", "טיבותא", "למשה"]) ∧
    (recipient = «moses» ∧ (purpose true c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (k : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 16).take 4 = ["לאחזוקי", "ליה", "טיבותא", "למשה"]) ∧
    (purpose k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KnowledgeAndCreditForMoses
