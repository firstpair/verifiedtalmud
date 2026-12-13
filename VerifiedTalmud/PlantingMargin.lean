import VerifiedTalmud.Catalog

namespace Talmud.PlantingMargin
open Catalog
set_option autoImplicit false

def enough (p : Person) (d r : Nat) := p=«rabbah-b-avuha» ∧ ((r=3 ∨ r=14 ∨ r=30) ∧ r+30≤d)

theorem minimum (d r : Nat) (x : enough «rabbah-b-avuha» d r) : 33≤d ∧ (d<44 → r=3) := by
  unfold enough at *
  grind

theorem middle (d : Nat) : (enough «rabbah-b-avuha» d 14 ∧ ¬enough «rabbah-b-avuha» d 30) ↔ 44≤d ∧ d<60 := by
  unfold enough at *
  grind

end Talmud.PlantingMargin
