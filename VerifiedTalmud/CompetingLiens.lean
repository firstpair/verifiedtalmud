import VerifiedTalmud.Catalog

namespace Talmud.CompetingLiens
open Catalog
set_option autoImplicit false

def option (p : Person) (e a : Nat) := p=«rav-huna» ∧ (e=200 ∧ a=0 ∨ e=0 ∧ a=300)

theorem exclusive (e a : Nat) (h : option «rav-huna» e a) : e+a≤300 ∧ (e+a=300 ↔ e=0) := by
  unfold option at *
  grind

theorem difference (e a x y : Nat) (h : option «rav-huna» e a) (k : option «rav-huna» x y) (z : e+a<x+y) : e=x+200 ∧ a+300=y ∧ x+y=e+a+100 := by
  unfold option at *
  grind

end Talmud.CompetingLiens
