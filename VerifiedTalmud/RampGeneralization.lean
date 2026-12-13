import VerifiedTalmud.Catalog

namespace Talmud.RampGeneralization
open Catalog
set_option autoImplicit false

def ramp (p : Person) (w t r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w ∧ (t ∨ ¬r))

theorem limit (w t : Prop) : (ramp «rabbi-yochanan-b-napacha» w t False ∧ ¬ramp «rabbi-yochanan-b-napacha» w t True) ↔ w ∧ ¬t := by
  unfold ramp at *
  grind

theorem outside (t r : Prop) (h : ramp «rabbi-yochanan-b-napacha» True t r) (x : ¬t) : ¬r ∧ ¬ramp «rabbi-yochanan-b-napacha» False t False := by
  unfold ramp at *
  grind

end Talmud.RampGeneralization
