import VerifiedTalmud.Catalog

namespace Talmud.TenthsByVessel
open Catalog
set_option autoImplicit false

def cover (p : Person) (v : Prop) (n : Nat) := p=«rabi» ∧ ((v ∧ 1≤n ∧ n≤60) ∨ (¬v ∧ n=1))

theorem split (n : Nat) : cover «rabi» True n ∧ ¬cover «rabi» False n ↔ 2≤n ∧ n≤60 := by
  unfold cover at *
  grind

theorem pair (n : Nat) (x : cover «rabi» True n) : cover «rabi» True (61-n) ∧ n≠61-n := by
  unfold cover at *
  grind

end Talmud.TenthsByVessel
