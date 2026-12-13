import VerifiedTalmud.Catalog

namespace Talmud.MixedSightings
open Catalog
set_option autoImplicit false

def additional (p : Person) (n d : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (n+d=3 ∧ 0<n ∧ 0<d ∧ d≥2)

theorem criterion (n d : Nat) (x : n+d=3) (a : 0<n) (b : 0<d) : additional «rabbi-yochanan-b-napacha» n d ↔ n<d := by
  unfold additional at *
  grind

theorem transpose (n d : Nat) (x : n+d=3) (a : 0<n) (b : 0<d) : (additional «rabbi-yochanan-b-napacha» n d ↔ ¬ additional «rabbi-yochanan-b-napacha» d n) ∧ n≠d := by
  unfold additional at *
  grind

end Talmud.MixedSightings
