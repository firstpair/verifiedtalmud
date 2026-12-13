import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 22b:11-12. Rav Tovi bar Mattana draws a prohibition of indirect damage from the ladder case.
MODEL: Distinguish immediate causation from a risk mediated by another agent. Compare against a direct-only test and infer no compensatory liability.
-/
namespace Talmud.IndirectDamageRestraint
open Catalog

def test (v : Person) (d i : Prop) := v=«rav-tovi-b-matana» ∧ (d ∨ i)

theorem criterion (d i : Prop) :
    test «rav-tovi-b-matana» d i ∧ ¬test «rav-tovi-b-matana» d False ↔ i ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d i : Prop) (h : test «rav-tovi-b-matana» d i) :
    ¬test «rav-tovi-b-matana» False i ↔ d ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.IndirectDamageRestraint
