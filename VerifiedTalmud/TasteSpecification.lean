import VerifiedTalmud.Catalog

namespace Talmud.TasteSpecification
open Catalog
set_option autoImplicit false

def small (p : Person) (s t : Prop) := p=«rava» ∧ (s ∨ t)

theorem residual (s t : Prop) (x : small «rava» s t) : ¬small «rava» False t ↔ s ∧ ¬t := by
  unfold small at *
  grind

theorem both (s t : Prop) : small «rava» s False ∧ small «rava» False t ↔ s ∧ t := by
  unfold small at *
  grind

end Talmud.TasteSpecification
