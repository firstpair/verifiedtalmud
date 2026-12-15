import VerifiedTalmud.Catalog
/-! 18a:12. Model two possible sources of disagreement. The reply invokes the existing dispute of Sumakhos and the Rabbis as an alternative to differing classifications. Only after excluding the alternative can one deduce a difference on the force question from disagreement alone. -/
namespace Talmud.AnAlternativeExplanationThroughSumakhos
open Catalog

def words : List String := ["לא", "בפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]

abbrev explains75 (differenceOfForce priorDispute : Bool) := differenceOfForce || priorDispute

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 2).take 1 = ["דסומכוס"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     (words.drop 0).take 5 = ["לא", "בפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]) ∧
    (explains75 false true = true ∧ explains75 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «sumkhos» = true ∧
     (words.drop 1).take 4 = ["בפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי"]) ∧
    (((explains75 false p = false) ↔ p = false) ∧ explains75 true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AnAlternativeExplanationThroughSumakhos
