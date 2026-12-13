import VerifiedTalmud.Catalog

namespace Talmud.CarobExclusion
open Catalog
set_option autoImplicit false

def partOfSale (p : Person) (g e : Prop) := p=«rav-sheshet» ∧ g ∧ ¬e

theorem mistake (g e : Prop) : (¬e ∧ ¬partOfSale «rav-sheshet» g e) ↔ ¬g ∧ ¬e := by
  unfold partOfSale at *
  grind

theorem contrast (g : Prop) : (partOfSale «rav-sheshet» g False ↔ partOfSale «rav-sheshet» g True) ↔ ¬g := by
  unfold partOfSale at *
  grind

end Talmud.CarobExclusion
