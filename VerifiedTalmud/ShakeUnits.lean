import VerifiedTalmud.Catalog

namespace Talmud.ShakeUnits
open Catalog
set_option autoImplicit false

def shakes (p : Person) (z : Prop) (d : Nat) := p=«rav-zera» ∧ (z ∧ 6≤d ∨ ¬z ∧ 3≤d)

theorem gap (d : Nat) : (shakes «rav-zera» False d ∧ ¬ shakes «rav-zera» True d) ↔ 3≤d ∧ d<6 := by
  unfold shakes at *
  grind

theorem doubling (d : Nat) : (shakes «rav-zera» True (2*d) ↔ shakes «rav-zera» False d) ∧ ¬ shakes «rav-zera» True 3 := by
  unfold shakes at *
  grind

end Talmud.ShakeUnits
