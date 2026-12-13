import VerifiedTalmud.Catalog

namespace Talmud.DirectionOfGift
open Catalog
set_option autoImplicit false

def gift (p : Person) (a b c d : Prop) := p=«abaye» ∧ ((a ↔ b) ∧ (c → a) ∧ (d → b))

theorem counter (a b c d : Prop) (x : gift «abaye» a b c d) (h : c ∨ d) : a ∧ b ∧ gift «abaye» a b d c := by
  unfold gift at *
  grind

theorem both (a b : Prop) : (gift «abaye» a b True False ∧ gift «abaye» a b False True) ↔ a ∧ b := by
  unfold gift at *
  grind

end Talmud.DirectionOfGift
