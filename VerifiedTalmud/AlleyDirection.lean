import VerifiedTalmud.Catalog

namespace Talmud.AlleyDirection
open Catalog
set_option autoImplicit false

def reading (p : Person) (t : Prop) (d : Nat) := p=«rav-zera» ∧ (t ∨ d≤4)

theorem disagreement (d : Nat) : (reading «rav-zera» True d ∧ ¬ reading «rav-zera» False d) ↔ 4<d := by
  unfold reading at *
  grind

theorem twoLegs (a b : Nat) (x : reading «rav-zera» False a) (y : reading «rav-zera» False b) : (reading «rav-zera» False (a+b) ↔ b≤4-a) ∧ reading «rav-zera» True (a+b) ∧ a+b≤8 := by
  unfold reading at *
  grind

end Talmud.AlleyDirection
