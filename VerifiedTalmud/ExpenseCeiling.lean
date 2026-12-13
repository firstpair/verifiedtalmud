import VerifiedTalmud.Catalog

namespace Talmud.ExpenseCeiling
open Catalog
set_option autoImplicit false

def refund (p : Person) (e s r : Nat) := p=«rava» ∧ ((e≤s ∧ r=e) ∨ (s<e ∧ r=s))

theorem cap (e s r : Nat) (x : refund «rava» e s r) : e-r=e-s ∧ (r=e ↔ e≤s) := by
  unfold refund at *
  grind

theorem inflate (e s r k : Nat) (x : refund «rava» e s r) (h : 0<k) : refund «rava» (e+k) s r ↔ s≤e := by
  unfold refund at *
  grind

end Talmud.ExpenseCeiling
