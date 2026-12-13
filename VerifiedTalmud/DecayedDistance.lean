import VerifiedTalmud.Catalog

namespace Talmud.DecayedDistance
open Catalog
set_option autoImplicit false

def clearance (p : Person) (d x : Nat) := p=«rav-zera» ∧ (x=4-d)

theorem shortfall (d x : Nat) (h : clearance «rav-zera» d x) : (x=0 ↔ 4≤d) ∧ 4≤d+x := by
  unfold clearance at *
  grind

theorem pair (d e x y : Nat) (h : clearance «rav-zera» d x) (k : clearance «rav-zera» e y) (a : d≤e) : y≤x ∧ 4≤e+x := by
  unfold clearance at *
  grind

end Talmud.DecayedDistance
