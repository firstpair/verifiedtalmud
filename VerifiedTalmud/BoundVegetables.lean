import VerifiedTalmud.Catalog

namespace Talmud.BoundVegetables
open Catalog
set_option autoImplicit false

def eligible (b i t d : Nat) := (b≤i ∧ i≤t ∧ t<d)

theorem prior (b i t d : Nat) (x : eligible b i t d) : b<d ∧ i<d ∧ t-b≥i-b := by
  unfold eligible at *
  grind

theorem delay (b i t d k : Nat) (x : eligible b i t d) : eligible b i (t+k) d ↔ k<d-t := by
  unfold eligible at *
  grind

end Talmud.BoundVegetables
