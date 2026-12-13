import VerifiedTalmud.Catalog

namespace Talmud.LightAndDarkness
open Catalog
set_option autoImplicit false

def petition (p : Person) (i n : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (3<i ∧ i+3≤n)

theorem mirror (i n : Nat) (x : petition «rabbi-yehoshua-b-levi» i n) : petition «rabbi-yehoshua-b-levi» (n+1-i) n := by
  unfold petition at *
  grind

theorem span (i j n : Nat) (x : petition «rabbi-yehoshua-b-levi» i n) (y : petition «rabbi-yehoshua-b-levi» j n) (z : i≤j) : j-i+7≤n := by
  unfold petition at *
  grind

end Talmud.LightAndDarkness
