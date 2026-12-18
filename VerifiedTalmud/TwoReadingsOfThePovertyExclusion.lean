import VerifiedTalmud.Catalog
/-! 17b:15. Expand the backward reference as in the aligned explanation. The wealthy sponsor of a poor patient owes the full offering. The Rabbis use it for a poor sponsor of a wealthy patient. Compare the specific work done by this phrase in each reading. -/
namespace Talmud.TwoReadingsOfThePovertyExclusion
open Catalog

def words : List String := ["ואלא", "הוא", "למה", "לי", "לרבי", "כדאית", "ליה", "ולרבנן", "כדאית", "להו"]

abbrev excludes1286 (rebbi payerRich patientRich : Bool) := payerRich = rebbi ∧ patientRich ≠ rebbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 3 = ["לרבי", "כדאית", "ליה"]) ∧
    (excludes1286 true true false ∧ ¬ excludes1286 true false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p q : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["ולרבנן", "כדאית", "להו"]) ∧
    ((excludes1286 true p q ∨ excludes1286 false p q) ↔ p ≠ q) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.TwoReadingsOfThePovertyExclusion
