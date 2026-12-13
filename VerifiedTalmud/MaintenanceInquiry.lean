import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 13:1:4. Rabbi questions whether the husband supplied support by sending or leaving funds.
MODEL: Represent the two possible sources as separately requiring exclusion to dismiss the objection. The conclusion is evidentiary and does not decide the widow debate.
-/
namespace Talmud.MaintenanceInquiry
open Catalog

def test (v : Person) (s l : Prop) := v=«rabi» ∧ ((s ∨ l))

theorem criterion (s l : Prop) :
    ¬test «rabi» s l ↔ ¬s ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (s l : Prop) :
    test «rabi» s l ∧ ¬test «rabi» False l ↔ s ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.MaintenanceInquiry
