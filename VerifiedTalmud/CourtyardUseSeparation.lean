import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 16a:1. The proposed Rabbi Tarfon reading assigns different domain classifications by separate use rights.
MODEL: Assume victim access for both uses and test private status by exclusion of the other party for produce or oxen. No adjudication among later readings.
-/
namespace Talmud.CourtyardUseSeparation
open Catalog

def test (v : Person) (p t o : Prop) := v=«rabbi-tarfon» ∧ (((p ∧ ¬t) ∨ (¬p ∧ ¬o)))

theorem criterion (t o : Prop) :
    test «rabbi-tarfon» True t o ∧ ¬test «rabbi-tarfon» False t o ↔ ¬t ∧ o := by
  simp [test] at * <;> grind

theorem boundary (t o : Prop) :
    (test «rabbi-tarfon» True t o ↔ test «rabbi-tarfon» False t o) ↔ (t ↔ o) := by
  simp [test] at * <;> grind

end Talmud.CourtyardUseSeparation
