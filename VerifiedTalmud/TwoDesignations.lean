import VerifiedTalmud.Catalog
/-! 69b:1–2. ANALOGY Compare the ordinary double declaration with a first clause made conditional on the second. -/
namespace Talmud.TwoDesignations
open Catalog

def second (p : Person) (initial dependent : Bool) :=
  dependent = true ∨ (p = «rabbi-yose-b-chalafta» ∧ initial = true)

theorem disagreement (i d : Bool) :
    (second «rabbi-yose-b-chalafta» i d ∧ ¬second «rabbi-meir» i d) ↔ i = true ∧ d = false := by
  cases i <;> cases d <;> simp [second,show «rabbi-meir» ≠ «rabbi-yose-b-chalafta» by decide]

theorem dependence (i : Bool) : second «rabbi-meir» i true ∧ second «rabbi-yose-b-chalafta» i true := by
  simp [second]

end Talmud.TwoDesignations
