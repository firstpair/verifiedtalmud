import VerifiedTalmud.Catalog

namespace Talmud.WatchIntervals
open Catalog
set_option autoImplicit false

def watch (p : Person) (k d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ d=7*k

theorem alignment (k d : Nat) (h : watch «rabbi-yochanan-b-napacha» k d) : d≠30 := by
  unfold watch at *
  grind

theorem common (k d n : Nat) (h : watch «rabbi-yochanan-b-napacha» k d) (x : d=30*n) : k=30*(n/7) ∧ n % 7=0 := by
  unfold watch at *
  grind

end Talmud.WatchIntervals
