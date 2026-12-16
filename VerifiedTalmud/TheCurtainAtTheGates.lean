import VerifiedTalmud.Catalog
/-! 54a:15. Require the Ark’s cherubs, present in the First Temple, and a curtain. The initial reading locates the curtain at the inner partition, where the First Temple had a wall. The gate reading supplies curtains in the First Temple while retaining the requirement of the cherubs. -/
namespace Talmud.TheCurtainAtTheGates
open Catalog

def words : List String := ["במאי", "עסקינן", "אי", "נימא", "במקדש", "ראשון", "מי", "הואי", "פרוכת", "אלא", "במקדש", "שני", "מי", "הוו", "כרובים", "לעולם", "במקדש", "ראשון", "ומאי", "פרוכת", "פרוכת", "דבבי"]

abbrev coherent339 (first gates : Bool) := first && (gates || !first)

theorem textualCase (f : Bool) :
    ((words.drop 4).take 5 = ["במקדש", "ראשון", "מי", "הואי", "פרוכת"] ∧
     (words.drop 10).take 5 = ["במקדש", "שני", "מי", "הוו", "כרובים"]) ∧
    (coherent339 f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 15).take 7 = ["לעולם", "במקדש", "ראשון", "ומאי", "פרוכת", "פרוכת", "דבבי"]) ∧
    (coherent339 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheCurtainAtTheGates
