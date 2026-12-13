import VerifiedTalmud.Catalog

namespace Talmud.CamelPrecedence
open Catalog
set_option autoImplicit false

def cross (p : Person) (x y : Nat) (a b : Prop) := p=«rabbah-b-rav-huna» ∧ (x≠y ∧ (a → y<x) ∧ (b → x<y))

theorem gridlock (x y : Nat) : ¬cross «rabbah-b-rav-huna» x y True True := by
  unfold cross at *
  grind

theorem release (x y : Nat) (a b : Prop) (h : cross «rabbah-b-rav-huna» x y a b) (r : x < y) (j : a ∨ b) : ¬a ∧ b := by
  unfold cross at *
  grind

end Talmud.CamelPrecedence
