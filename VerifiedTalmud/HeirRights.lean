import VerifiedTalmud.Catalog

namespace Talmud.HeirRights
open Catalog
set_option autoImplicit false

def eligible (p : Person) (i f : Prop) := p=«rav-nachman-b-yaakov» ∧ (i ∨ f)

theorem heir (i f : Prop) : eligible «rav-nachman-b-yaakov» i f ∧ ¬i ↔ ¬i ∧ f := by
  unfold eligible at *
  grind

theorem personal (i f : Prop) (h : eligible «rav-nachman-b-yaakov» i f) : (¬f → i) ∧ (¬i → f) ∧ (i → eligible «rav-nachman-b-yaakov» i False) := by
  unfold eligible at *
  grind

end Talmud.HeirRights
