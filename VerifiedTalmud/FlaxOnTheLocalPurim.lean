import VerifiedTalmud.Catalog
/-! 5b:8. Treat the recorded censure as the evidence at issue. Do not infer a causal law about the crop. The answer places the worker on his own day of observance. -/
namespace Talmud.FlaxOnTheLocalPurim
open Catalog

def words : List String := ["איני", "והא", "רב", "חזייה", "לההוא", "גברא", "דהוה", "קא", "שדי", "כיתנא", "בפוריא", "ולטייה", "ולא", "צמח", "כיתניה", "התם", "בר", "יומא", "הוה"]

abbrev counterexample (observes worked censured : Bool) := observes = false ∧ worked = true ∧ censured = true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["והא", "רב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["שדי", "כיתנא", "בפוריא"] ∧
     (words.drop 11).take 4 = ["ולטייה", "ולא", "צמח", "כיתניה"]) ∧
    (counterexample o true true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["התם", "בר", "יומא", "הוה"]) ∧
    (¬ counterexample true w c) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.FlaxOnTheLocalPurim
