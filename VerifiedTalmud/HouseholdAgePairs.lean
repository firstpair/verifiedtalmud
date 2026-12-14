import VerifiedTalmud.Catalog

namespace Talmud.HouseholdAgePairs
open Catalog
set_option autoImplicit false

def report (p : Person) (g b : Nat) := p=«rav-chisda» ∧ (g=3 ∧ b=9 ∨ g=11 ∧ b=12)

theorem gap (g b : Nat) (h : report «rav-chisda» g b) : g<b ∧ (b-g=6 ↔ g=3) ∧ (b-g=1 ↔ b=12) := by
  unfold report at *
  grind

theorem shift (g b x y : Nat) (h : report «rav-chisda» g b) (k : report «rav-chisda» x y) (l : g<x) : x-g=8 ∧ y-b=3 ∧ (b-g)-(y-x)=5 := by
  unfold report at *
  grind

end Talmud.HouseholdAgePairs
