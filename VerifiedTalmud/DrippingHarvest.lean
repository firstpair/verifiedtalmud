import VerifiedTalmud.Catalog

namespace Talmud.DrippingHarvest
open Catalog
set_option autoImplicit false

def finalView (p : Person) (w j : Prop) := p=«hillel» ∧ (w ∧ j)

theorem intention (j : Prop) : (finalView «hillel» True j ∧ ¬finalView «hillel» False j) ↔ j := by
  unfold finalView at *
  grind

theorem insufficient (w : Prop) : (finalView «hillel» w True ∧ ¬finalView «hillel» w False) ↔ w := by
  unfold finalView at *
  grind

end Talmud.DrippingHarvest
