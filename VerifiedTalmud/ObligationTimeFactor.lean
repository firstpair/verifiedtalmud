import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:7:1. The mishna distinguishes time-dependent positive commands and separately excepts three prohibitions.
MODEL: Compare the stated general categories for women. Let p be positive form, t time dependence and e the named negative exception. Ignore e for positive commands. This does not decide cases outside the classification.
-/
namespace Talmud.ObligationTimeFactor
open Catalog

def test (p t e : Prop) := p ∧ ¬t ∨ ¬p ∧ ¬e

theorem criterion (p e : Prop) :
    test p False e ∧ ¬test p True e ↔ p := by
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    ((test True t e ↔ test False t e) ↔ (t ↔ e)) := by
  simp [test] at * <;> grind

end Talmud.ObligationTimeFactor
