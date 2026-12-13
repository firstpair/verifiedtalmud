import VerifiedTalmud.Catalog

namespace Talmud.PorridgeChange
open Catalog
set_option autoImplicit false

def grain (p : Person) (g f z : Prop) := p=«rava» ∧ (g ∧ (f ∨ z))

theorem revision (g f : Prop) : (grain «rava» g f True ∧ ¬grain «rava» g f False) ↔ g ∧ ¬f := by
  unfold grain at *
  grind

theorem invariance (g : Prop) : (grain «rava» g True True ↔ grain «rava» g False True) ∧ ((grain «rava» g True False ↔ grain «rava» g False False) ↔ ¬g) := by
  unfold grain at *
  grind

end Talmud.PorridgeChange
