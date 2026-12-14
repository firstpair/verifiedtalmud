import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 11a:9. One solution reverses the final attribution to Rabbi Shimon and another keeps the distinction.
MODEL: Test a proposed permission verdict for him, marking the claimed exception rather than ignorance with e, and reversal with x.
-/
namespace Talmud.WineExceptionReadings
open Catalog

def test (v : Person) (e x p : Prop) := v=«shimon-bar-yochai» ∧ ((p ↔ (¬e ∨ x)))

theorem criterion (e p : Prop) :
    ¬(test «shimon-bar-yochai» e True p ↔ test «shimon-bar-yochai» e False p) ↔ e := by
  simp [test] at * <;> grind

theorem boundary (x p : Prop) :
    test «shimon-bar-yochai» False x p ∧ test «shimon-bar-yochai» True x p ↔ x ∧ p := by
  simp [test] at * <;> grind

end Talmud.WineExceptionReadings
