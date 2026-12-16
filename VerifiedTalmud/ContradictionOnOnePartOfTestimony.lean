import VerifiedTalmud.Catalog
/-! 31b:1. The end of 31a contrasts Rava and Rav Nahman. A contradiction about use can affect an otherwise uncontradicted ancestral claim only on the joint reading. The reply takes the conflict to concern profits alone. It leaves ancestral title available as evidence under separate evaluation. -/
namespace Talmud.ContradictionOnOnePartOfTestimony
open Catalog

def words : List String := ["באבהתא", "מי", "אתכחש"]

abbrev retain478 (separate fruitConflict titleConflict : Bool) := !titleConflict && (separate || !fruitConflict)

theorem textualCase (f t : Bool) :
    ((words.drop 0).take 1 = ["באבהתא"]) ∧
    (retain478 true f t ≠ retain478 false f t ↔ f = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence  :
    ((words.drop 1).take 2 = ["מי", "אתכחש"]) ∧
    (retain478 true true false = true ∧ retain478 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContradictionOnOnePartOfTestimony
