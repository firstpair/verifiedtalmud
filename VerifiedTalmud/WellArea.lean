import VerifiedTalmud.Catalog

namespace Talmud.WellArea
open Catalog
set_option autoImplicit false

def fits (p : Person) (a u : Nat) := p=«rabbi-yehudah-b-ilai» ∧ a≤2*u

theorem increment (a b u : Nat) (h : fits «rabbi-yehudah-b-ilai» a u) : fits «rabbi-yehudah-b-ilai» (a+b) u ↔ b≤2*u-a := by
  unfold fits at *
  grind

theorem joint (a b u : Nat) (h : fits «rabbi-yehudah-b-ilai» a u) (k : fits «rabbi-yehudah-b-ilai» b u) (x : ¬fits «rabbi-yehudah-b-ilai» (a+b) u) : (u<a ∨ u<b) ∧ a+b≤4*u := by
  unfold fits at *
  grind

end Talmud.WellArea
