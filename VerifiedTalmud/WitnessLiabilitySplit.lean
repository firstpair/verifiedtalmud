import VerifiedTalmud.Catalog

namespace Talmud.WitnessLiabilitySplit
open Catalog
set_option autoImplicit false

def allocation (v a b : Nat) := (a=2*v ∧ (b=2*v ∨ b=3*v))

theorem sum (v a b : Nat) (x : allocation v a b) : (a+b=4*v ∨ a+b=5*v) ∧ a≤b := by
  unfold allocation at *
  grind

theorem residual (v a b : Nat) (x : allocation v a b) (h : 0<v) : b-a≤v ∧ (b>a ↔ a+b=5*v) := by
  unfold allocation at *
  grind

end Talmud.WitnessLiabilitySplit
