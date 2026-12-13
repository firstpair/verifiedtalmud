import VerifiedTalmud.Catalog

namespace Talmud.TwitchingState
open Catalog
set_option autoImplicit false

def separated (p : Person) (t d v : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t<d ∧ t≤v)

theorem persists (t d v : Nat) (x : separated «rabbi-yochanan-b-napacha» t d v) (y : d≤v) : separated «rabbi-yochanan-b-napacha» t d (v+1) ∧ t<v := by
  unfold separated at *
  grind

theorem boundary (t d v : Nat) (x : separated «rabbi-yochanan-b-napacha» t d v) (y : d≤v) : ¬separated «rabbi-yochanan-b-napacha» (t+1) d v ↔ t+1=d := by
  unfold separated at *
  grind

end Talmud.TwitchingState
