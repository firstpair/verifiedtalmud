import VerifiedTalmud.Catalog

namespace Talmud.DentalMaterials
open Catalog
set_option autoImplicit false

def goOut (p : Person) (g r : Prop) := p=«rav-zera» ∧ (¬g ∨ r)

theorem complaint (g : Prop) : (goOut «rav-zera» g True ∧ ¬goOut «rav-zera» g False) ↔ g := by
  unfold goOut at *
  grind

theorem replacement (r : Prop) : (goOut «rav-zera» True r ↔ goOut «rav-zera» False r) ↔ r := by
  unfold goOut at *
  grind

end Talmud.DentalMaterials
