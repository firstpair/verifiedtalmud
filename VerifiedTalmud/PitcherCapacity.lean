import VerifiedTalmud.Catalog

namespace Talmud.PitcherCapacity
open Catalog
set_option autoImplicit false

def reading (n t : Nat) := (t=4*n)

theorem perChild (n : Nat) (h : reading n 120) : n=30 ∧ ¬reading 120 120 := by
  unfold reading at *
  grind

theorem counterfactual (t : Nat) (h : reading 120 t) : t=480 ∧ t-120=360 := by
  unfold reading at *
  grind

end Talmud.PitcherCapacity
