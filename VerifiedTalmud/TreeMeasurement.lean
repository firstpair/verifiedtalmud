import VerifiedTalmud.Catalog

namespace Talmud.TreeMeasurement
open Catalog
set_option autoImplicit false

def withinRange (p : Person) (l u d : Nat) := p=«rabbi-yirmeyah» ∧ (l≤d ∧ d≤u)

theorem wide (l u a b : Nat) (x : withinRange «rabbi-yirmeyah» l u a) (h : b≤a) : ¬ withinRange «rabbi-yirmeyah» l u b ↔ b<l := by
  unfold withinRange at *
  grind

theorem narrow (l u a b : Nat) (x : withinRange «rabbi-yirmeyah» l u b) (h : b≤a) : ¬ withinRange «rabbi-yirmeyah» l u a ↔ u<a := by
  unfold withinRange at *
  grind

end Talmud.TreeMeasurement
