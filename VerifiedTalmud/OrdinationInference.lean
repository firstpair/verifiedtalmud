import VerifiedTalmud.Catalog

namespace Talmud.OrdinationInference
open Catalog

/- SOURCE: Sanhedrin 14a:10.
MODELING: Zeira presents himself after hearing Elazar’s second maxim. Separate availability for ordination from actual elevation. -/

def maxim (p : Person) (promoted : Prop) (forgiven : Prop) := p=«rabbi-elazar-b-pedat» ∧ (promoted → forgiven)

def action (p : Person) (available : Prop) := p=«rav-zera» ∧ available

theorem missingElevation (available : Prop) (promoted : Prop) (forgiven : Prop) : action «rav-zera» available → ¬forgiven → (maxim «rabbi-elazar-b-pedat» promoted forgiven ↔ ¬promoted) := by
  unfold maxim action at *
  grind

theorem furtherBridge (available : Prop) (promoted : Prop) (forgiven : Prop) : action «rav-zera» available → maxim «rabbi-elazar-b-pedat» promoted forgiven → (available → promoted) → forgiven := by
  unfold maxim action at *
  grind

end Talmud.OrdinationInference
