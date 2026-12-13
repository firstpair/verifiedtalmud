import VerifiedTalmud.Catalog

namespace Talmud.RestitutionWatch
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (n t : Nat) := p=«rava» ∧ n≤t

theorem combine (n t m u : Nat) (x : sufficient «rava» n t) (y : sufficient «rava» m u) : sufficient «rava» (n+m) (t+u) ∧ t+u-(n+m)=(t-n)+(u-m) := by
  unfold sufficient at *
  grind

theorem shortfall (n t m u : Nat) (x : ¬sufficient «rava» n t) (y : sufficient «rava» (n+m) (t+u)) : n-t≤u-m ∧ m<u := by
  unfold sufficient at *
  grind

end Talmud.RestitutionWatch
