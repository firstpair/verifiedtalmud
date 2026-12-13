import VerifiedTalmud.Catalog

namespace Talmud.OilBalance
open Catalog
set_option autoImplicit false

def loss (p : Person) (a l u r : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (12+a=l+u+r)

theorem shortage (a l u r : Nat) (h : loss «rabbi-yehudah-b-ilai» a l u r) (x : 12<u) : l+r<a ∧ 0<a := by
  unfold loss at *
  grind

theorem retained (a l u : Nat) (h : loss «rabbi-yehudah-b-ilai» a l u 12) : a=l+u ∧ (0<u → l<a) := by
  unfold loss at *
  grind

end Talmud.OilBalance
