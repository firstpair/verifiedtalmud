import VerifiedTalmud.Catalog

namespace Talmud.ExileBalance
open Catalog
set_option autoImplicit false

def remission (p : Person) (n r : Nat) := p=«cain» ∧ (n=2 ∧ r=1)

theorem half (n r : Nat) (x : remission «cain» n r) : n-r=r ∧ r<n := by
  unfold remission at *
  grind

theorem scale (n r k : Nat) (x : remission «cain» n r) : k*n=k*r+k*r ∧ (k*r=0 ↔ k=0) := by
  unfold remission at *
  grind

end Talmud.ExileBalance
