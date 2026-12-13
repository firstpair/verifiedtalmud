import VerifiedTalmud.Catalog

namespace Talmud.OfferingUniformity
open Catalog
set_option autoImplicit false

def accept (p : Person) (a b : Prop) := p=«rav-nachman-b-yaakov» ∧ (a ↔ b)

theorem both (a b : Prop) (h : accept «rav-nachman-b-yaakov» a b) (x : a ∨ b) : a ∧ b := by
  unfold accept at *
  grind

theorem excluded : accept «rav-nachman-b-yaakov» False False ∧ accept «rav-nachman-b-yaakov» True True := by
  unfold accept at *
  grind

end Talmud.OfferingUniformity
