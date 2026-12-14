import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:1:14. Two explanatory distinctions separate the conflicting guardian statements.
MODEL: Compare two cases, tracking permanent appointment and maturity of the orphan independently. A proposed distinction can explain contrasting outcomes only if that feature differs, without fixing which outcome belongs to which side.
-/
namespace Talmud.GuardianReconciliationAxes
open Catalog

def test (p q a b : Prop) := ¬(p ↔ q) ∨ ¬(a ↔ b)

theorem criterion (p q a b : Prop) :
    test p q a b ∧ ¬test p q a a ↔ (p ↔ q) ∧ ¬(a ↔ b) := by
  simp [test] at * <;> grind

theorem boundary (p q a b : Prop) :
    ¬test p q a b ↔ (p ↔ q) ∧ (a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.GuardianReconciliationAxes
