import VerifiedTalmud.Catalog

namespace Talmud.WatchLaundry
open Catalog
set_option autoImplicit false

def watch (p : Person) (d : Nat) (a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (1≤d ∧ d≤7 ∧ (a ↔ d=5))

theorem adjacent (d : Nat) (a b : Prop) (x : watch «rabbi-yochanan-b-napacha» d a) (y : watch «rabbi-yochanan-b-napacha» (d+1) b) : ¬(a ∧ b) ∧ (a ∨ b ↔ d=4 ∨ d=5) := by
  unfold watch at *
  grind

theorem lastDay (d : Nat) (a : Prop) (x : watch «rabbi-yochanan-b-napacha» d a) (h : 5<d) : ¬a ∧ d-5≤2 ∧ d-5>0 := by
  unfold watch at *
  grind

end Talmud.WatchLaundry
