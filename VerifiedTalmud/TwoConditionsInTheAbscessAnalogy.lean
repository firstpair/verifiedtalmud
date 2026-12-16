import VerifiedTalmud.Catalog
/-! 7a:1. The argument describes the material in the abscess as both pooled and detached. These are predicates of the textual analogy. The second case lacks detachment on this account. The test tracks applicability of the proposed analogy alone. -/
namespace Talmud.TwoConditionsInTheAbscessAnalogy
open Catalog

def words : List String := ["פטור", "התם", "פקיד", "ועקיר", "הכא", "פקיד", "ולא", "עקיר"]

abbrev comparable634 (pooled detached : Bool) := pooled && detached

theorem textualCase  :
    ((words.drop 1).take 3 = ["התם", "פקיד", "ועקיר"]) ∧
    (comparable634 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 4).take 4 = ["הכא", "פקיד", "ולא", "עקיר"]) ∧
    (comparable634 true d ≠ comparable634 true true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwoConditionsInTheAbscessAnalogy
