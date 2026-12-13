import VerifiedTalmud.Catalog

namespace Talmud.LipBoundary
open Catalog
set_option autoImplicit false

def objection (p : Person) (l c a : Prop) := p=«rav-zera» ∧ (l ∧ ¬a ∧ (c → a))

theorem boundary (l c a : Prop) (x : objection «rav-zera» l c a) : ¬c ∧ ¬(l → a) := by
  unfold objection at *
  grind

theorem scope (l c a : Prop) (x : objection «rav-zera» l c a) : ¬(l → c) ∧ (c → l) ∧ ¬objection «rav-zera» l l a := by
  unfold objection at *
  grind

end Talmud.LipBoundary
