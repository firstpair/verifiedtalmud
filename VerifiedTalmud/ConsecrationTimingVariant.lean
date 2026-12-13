import VerifiedTalmud.Catalog

namespace Talmud.ConsecrationTimingVariant
open Catalog

/- SOURCE: Temurah 30b:26.
MODELING: Model Nahman's alternative report for offspring. Prior means sacred status at the event. Dissent selects Eliezer's restrictive side. -/

def verdict (p : Person) (prior : Prop) (dissent : Prop) (allowed : Prop) := p=«rav-nachman-b-yaakov» ∧ (allowed ↔ ¬prior ∨ ¬dissent)

theorem disputedCases (prior : Prop) (dissent : Prop) (allowed : Prop) : verdict «rav-nachman-b-yaakov» prior dissent allowed → ∀ other : Prop, verdict «rav-nachman-b-yaakov» prior (¬dissent) other → (¬(other ↔ allowed) ↔ prior) := by
  unfold verdict at *
  grind

theorem scopeOfRejection (prior : Prop) (dissent : Prop) (allowed : Prop) : verdict «rav-nachman-b-yaakov» prior dissent allowed → (¬allowed ↔ prior ∧ dissent) := by
  unfold verdict at *
  grind

end Talmud.ConsecrationTimingVariant
