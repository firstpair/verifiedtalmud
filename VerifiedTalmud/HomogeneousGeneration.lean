import VerifiedTalmud.Catalog

namespace Talmud.HomogeneousGeneration
open Catalog
set_option autoImplicit false

def generation (p : Person) (r g : Nat) (a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a → r=0 ∨ g=0))

theorem mixed (r g : Nat) : ¬generation «rabbi-yochanan-b-napacha» r g True ↔ 0<r ∧ 0<g := by
  unfold generation at *
  grind

theorem fragile (r g : Nat) (x : generation «rabbi-yochanan-b-napacha» r g True) (h : 0<r+g) : (generation «rabbi-yochanan-b-napacha» (r+1) g True ↔ ¬generation «rabbi-yochanan-b-napacha» r (g+1) True) := by
  unfold generation at *
  grind

end Talmud.HomogeneousGeneration
