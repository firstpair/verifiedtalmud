import VerifiedTalmud.Catalog

namespace Talmud.ChoirShortfall
open Catalog
set_option autoImplicit false

def choir (a m k : Nat) := (a<k ∧ k≤a+m)

theorem shortfall (a m k : Nat) (h : choir a m k) : 0<k-a ∧ k-a≤m ∧ a<a+m := by
  unfold choir at *
  grind

theorem replacement (a m k r : Nat) (h : choir a m k) (x : r≤m) : (a+r≥k ↔ r≥k-a) ∧ a+r+(m-r)=a+m := by
  unfold choir at *
  grind

end Talmud.ChoirShortfall
