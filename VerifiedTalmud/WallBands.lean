import VerifiedTalmud.Catalog

namespace Talmud.WallBands
open Catalog
set_option autoImplicit false

def edge (p : Person) (x h : Nat) := p=«rava» ∧ (x≤h ∧ (x≤1 ∨ h≤x+1))

theorem reflection (x h : Nat) (a : x≤h) : edge «rava» x h ↔ edge «rava» (h-x) h := by
  unfold edge at *
  grind

theorem middle (x h : Nat) (a : x≤h) : ¬edge «rava» x h ↔ 1<x ∧ x+1<h := by
  unfold edge at *
  grind

end Talmud.WallBands
