import VerifiedTalmud.Catalog

namespace Talmud.MercyPriority
open Catalog
set_option autoImplicit false

def requests (p : Person) (g n : Nat) := p=«rabbi-meir» ∧ (g=2 ∧ n=1)

theorem fraction (g n : Nat) (x : requests «rabbi-meir» g n) : g+n=3 ∧ g=2*n ∧ n<g := by
  unfold requests at *
  grind

theorem third (g n a b : Nat) (x : requests «rabbi-meir» g n) (h : a+b=g) (k : a=2) : b=0 ∧ n+b=1 := by
  unfold requests at *
  grind

end Talmud.MercyPriority
