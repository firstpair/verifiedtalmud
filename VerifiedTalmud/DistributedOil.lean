import VerifiedTalmud.Catalog

namespace Talmud.DistributedOil
open Catalog
set_option autoImplicit false

def division (p : Person) (q a b : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ a+b=q ∧ 0<a ∧ 0<b

theorem strict (q a b : Nat) (h : division «rabbi-shmuel-b-yitzhak» q a b) : a<q ∧ b<q ∧ (2*a≤q ∨ 2*b≤q) := by
  unfold division at *
  grind

theorem equal (q a b : Nat) (h : division «rabbi-shmuel-b-yitzhak» q a b) : a=b ↔ 2*a=q := by
  unfold division at *
  grind

end Talmud.DistributedOil
