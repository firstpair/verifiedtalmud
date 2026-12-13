import VerifiedTalmud.Catalog

namespace Talmud.MeasureRepair
open Catalog
set_option autoImplicit false

def repair (p : Person) (n t : Nat) (r : Prop) := p=«rabbi-levi» ∧ (t=n ∧ r)

theorem untraced (n t : Nat) (r : Prop) (h : t<n) : ¬ repair «rabbi-levi» n t r ∧ ¬ repair «rabbi-levi» n t True := by
  unfold repair at *
  grind

theorem difference (n t k : Nat) (h : t+k≤n) : (repair «rabbi-levi» n (t+k) True ∧ ¬ repair «rabbi-levi» n t True) ↔ 0<k ∧ k=n-t := by
  unfold repair at *
  grind

end Talmud.MeasureRepair
