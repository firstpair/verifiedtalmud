import VerifiedTalmud.Catalog

namespace Talmud.EggEvidence
open Catalog
set_option autoImplicit false

def exclude (p : Person) (s y : Prop) := p=«rav-zera» ∧ (s ∨ y)

theorem negative (s y : Prop) : ¬exclude «rav-zera» s y ↔ ¬s ∧ ¬y := by
  unfold exclude at *
  grind

theorem collision (s y c : Prop) (h : ¬exclude «rav-zera» s y) (a : c) : ¬(exclude «rav-zera» s y ↔ c) ∧ ¬s := by
  unfold exclude at *
  grind

end Talmud.EggEvidence
