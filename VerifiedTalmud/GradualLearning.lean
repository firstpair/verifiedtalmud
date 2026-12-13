import VerifiedTalmud.Catalog

namespace Talmud.GradualLearning
open Catalog
set_option autoImplicit false

def path (p : Person) (g : Prop) (x y : Nat) := p=«rav-huna» ∧ ((g ∧ x<y) ∨ (¬g ∧ y<x))

theorem compare (x y z : Nat) (a : path «rav-huna» True x y) (b : path «rav-huna» False x z) : z<y ∧ 2≤y-z := by
  unfold path at *
  grind

theorem chain (g : Prop) (x y z : Nat) (a : path «rav-huna» g x y) (b : path «rav-huna» g y z) : path «rav-huna» g x z ∧ x≠z := by
  unfold path at *
  grind

end Talmud.GradualLearning
