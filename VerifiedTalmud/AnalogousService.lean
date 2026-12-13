import VerifiedTalmud.Catalog

namespace Talmud.AnalogousService
open Catalog
set_option autoImplicit false

def precedent (p : Person) (a b : Prop) := p=«rav» ∧ (a ∧ b)

theorem service (a : Prop) : ¬precedent «rav» a False ∧ (precedent «rav» a True ↔ a) := by
  unfold precedent at *
  grind

theorem filter (a b : Prop) : (a ∧ ¬precedent «rav» a b) ↔ a ∧ ¬b := by
  unfold precedent at *
  grind

end Talmud.AnalogousService
