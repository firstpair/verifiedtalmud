import VerifiedTalmud.Catalog

namespace Talmud.VoluntarySupport
open Catalog
set_option autoImplicit false

def repay (p : Person) (n r : Nat) (o : Prop) := p=«rabbi-dosa-b-harkinas» ∧ (o → r=n) ∨ p=«rabban-yochanan-b-zakkai» ∧ r=0

theorem contest (n r : Nat) (h : 0<n) (x : repay «rabbi-dosa-b-harkinas» n r True) : ¬repay «rabban-yochanan-b-zakkai» n r True ∧ 0<r := by
  have distinct : «rabbi-dosa-b-harkinas» ≠ «rabban-yochanan-b-zakkai» := by decide
  unfold repay at *
  grind

theorem limits (n : Nat) (o : Prop) : (repay «rabbi-dosa-b-harkinas» n 0 o ∧ repay «rabban-yochanan-b-zakkai» n 0 o) ↔ ¬o ∨ n=0 := by
  have distinct : «rabbi-dosa-b-harkinas» ≠ «rabban-yochanan-b-zakkai» := by decide
  unfold repay at *
  grind

end Talmud.VoluntarySupport
