import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 74a:14-15. Rava narrows the purported counterexample to an animal unfit from formation.
MODEL: The objection uses absence of earlier fitness. Consider a possible earlier qualification and the disputed means of permitting it, not a final ruling.
-/
namespace Talmud.FitnessFromFormation
open Catalog

def test (v : Person) (f m p : Prop) := v=«rava» ∧ ((f → ¬p) ∧ ¬(p ∧ m))

theorem criterion (f m : Prop) :
    test «rava» f m False ∧ ¬test «rava» f m True ↔ f ∨ m := by
  simp [test] at * <;> grind

theorem boundary (f p : Prop) (h : test «rava» f True p) :
    ¬p ∧ test «rava» f False p := by
  simp [test] at * <;> grind

end Talmud.FitnessFromFormation
