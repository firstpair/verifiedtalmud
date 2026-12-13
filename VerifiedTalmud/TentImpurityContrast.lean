import VerifiedTalmud.Catalog

namespace Talmud.TentImpurityContrast
open Catalog
set_option autoImplicit false

def transmit (p : Person) (i c o : Prop) := p=«rava» ∧ (c ∨ (i ∧ o))

theorem tent (i c o : Prop) : (transmit «rava» i c o ∧ ¬transmit «rava» False c o) ↔ i ∧ o ∧ ¬c := by
  unfold transmit at *
  grind

theorem infer (i c o : Prop) (h : transmit «rava» i c o) (t : ¬c) : i ∧ o ∧ ¬transmit «rava» i c False := by
  unfold transmit at *
  grind

end Talmud.TentImpurityContrast
