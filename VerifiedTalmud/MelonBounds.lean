import VerifiedTalmud.Catalog

namespace Talmud.MelonBounds
open Catalog
set_option autoImplicit false

def span (p : Person) (x : Nat) (a b : Prop) := p=«rav-zera» ∧ ((a ↔ 8≤x) ∧ (b ↔ 12≤x))

theorem gap (x : Nat) (a b : Prop) (h : span «rav-zera» x a b) : (¬(a ↔ b) ↔ 8≤x ∧ x<12) ∧ (b → a) := by
  unfold span at *
  grind

theorem increase (x : Nat) (a b : Prop) (h : span «rav-zera» x a b) : span «rav-zera» (x+4) True a ∨ (x<4 ∧ ¬a ∧ ¬b) := by
  unfold span at *
  grind

end Talmud.MelonBounds
