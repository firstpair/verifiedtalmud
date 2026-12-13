import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 19b:11-14. A proposed explanation of Rabbi Shimon’s exception invokes later fitness but faces the first-year offering counterexample.
MODEL: Abstract the contrast between fitness tomorrow and fitness next year. Test the overly broad implication from eventual fitness to sanctity against a required exclusion, without replacing the final firstborn argument.
-/
namespace Talmud.LaterFitnessException
open Catalog

def test (v : Person) (t y e : Prop) := v=«shimon-bar-yochai» ∧ (((t ∨ y) → ¬e))

theorem criterion (t y e : Prop) (q : test «shimon-bar-yochai» t y e) (h : e) :
    ¬t ∧ ¬y := by
  simp [test] at * <;> grind

theorem boundary (t y e : Prop) :
    test «shimon-bar-yochai» t False e ∧ ¬test «shimon-bar-yochai» t y e ↔ ¬t ∧ y ∧ e := by
  simp [test] at * <;> grind

end Talmud.LaterFitnessException
