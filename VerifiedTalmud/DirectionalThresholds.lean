import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24a:4. Rav Pappa restricts the dispute over ritual status to deficiency from below.
MODEL: Model the stated purity conclusion using ordered levels of lower deficiency with positive cutoffs and a separate indicator of upper deficiency common to both accounts. Compare abstract cutoffs without assigning anatomical measures.
-/
namespace Talmud.DirectionalThresholds
open Catalog

def test (v : Person) (u : Prop) (x t : Nat) := v=«rav-pappa» ∧ (u ∨ t≤x)

theorem criterion (u : Prop) (x a b : Nat) :
    (test «rav-pappa» u x a ∧ ¬test «rav-pappa» u x b) ↔ ¬u ∧ a≤x ∧ x<b := by
  simp [test] at * <;> grind

theorem boundary (u : Prop) (x a b : Nat) (_h : a<b) :
    (test «rav-pappa» u (x+a) a ↔ test «rav-pappa» u (x+a) b) ↔ u ∨ b-a≤x := by
  simp [test] at * <;> grind

end Talmud.DirectionalThresholds
