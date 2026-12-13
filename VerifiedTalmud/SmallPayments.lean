import VerifiedTalmud.Catalog

namespace Talmud.SmallPayments
open Catalog
set_option autoImplicit false

def small (p : Person) (u a b : Nat) := p=«rav» ∧ a<u ∧ b<u

theorem pool (u a b : Nat) (h : small «rav» u a b) : u≤a+b ↔ u-a≤b := by
  unfold small at *
  grind

theorem upper (u a b : Nat) (h : small «rav» u a b) : a+b+2≤u+u := by
  unfold small at *
  grind

end Talmud.SmallPayments
