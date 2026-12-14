import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 112b:6. The discussion rejects payment before witnesses as burdensome and prepayment as contrary to deferred terms.
MODEL: Compare feasibility when attendance is tolerable and each party can relinquish deferral. No claim about unmentioned payment arrangements.
-/
namespace Talmud.WitnessedWageAlternatives
open Catalog

def test (w e l : Prop) := w ∨ e ∧ l

theorem criterion (w e l : Prop) :
    ¬test w e l ∧ test w True l ↔ ¬w ∧ ¬e ∧ l := by
  simp [test] at * <;> grind

theorem boundary (w e l : Prop) :
    test w e l ∧ test w (¬e) (¬l) ↔ w := by
  simp [test] at * <;> grind

end Talmud.WitnessedWageAlternatives
