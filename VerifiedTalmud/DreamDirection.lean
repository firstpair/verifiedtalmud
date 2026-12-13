import VerifiedTalmud.Catalog

namespace Talmud.DreamDirection
open Catalog
set_option autoImplicit false

def dreams (p : Person) (g b r s : Prop) := p=«rav-huna» ∧ ((g → ¬r) ∧ (b → ¬s))

theorem negative (g b r s : Prop) (x : dreams «rav-huna» g b r s) (y : r ∧ s) : ¬g ∧ ¬b := by
  unfold dreams at *
  grind

theorem silence (g b : Prop) : dreams «rav-huna» g b False False ∧ (dreams «rav-huna» g b True False ↔ ¬g) := by
  unfold dreams at *
  grind

end Talmud.DreamDirection
