import VerifiedTalmud.Catalog

namespace Talmud.UrgentTeruma
open Catalog
set_option autoImplicit false

def alternative (p : Person) (u e g : Prop) := p=«rav-bivi-b-abaye» ∧ (e ↔ u ∨ g)

theorem limits (e g : Prop) (x : alternative «rav-bivi-b-abaye» True e g) : e ∧ alternative «rav-bivi-b-abaye» True e True ∧ alternative «rav-bivi-b-abaye» True e False := by
  unfold alternative at *
  grind

theorem distinguish (e g : Prop) (x : alternative «rav-bivi-b-abaye» False e g) : (e ↔ g) ∧ ¬alternative «rav-bivi-b-abaye» False e (¬g) := by
  unfold alternative at *
  grind

end Talmud.UrgentTeruma
