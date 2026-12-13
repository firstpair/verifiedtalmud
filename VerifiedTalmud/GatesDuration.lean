import VerifiedTalmud.Catalog

namespace Talmud.GatesDuration
open Catalog
set_option autoImplicit false

def close (p : Person) (s d h t : Nat) := p=«rav» ∧ (s+d≤h ∧ h≤s+d+t)

theorem duration (s d h t : Nat) (x : close «rav» s d h t) : h-s-t≤d ∧ d≤h-s := by
  unfold close at *
  grind

theorem window (s d h e t : Nat) (x : close «rav» s d h t) (y : close «rav» s e h t) : d≤e+t ∧ e≤d+t := by
  unfold close at *
  grind

end Talmud.GatesDuration
