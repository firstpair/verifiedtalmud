import VerifiedTalmud.Catalog

namespace Talmud.RatificationThreshold
open Catalog

/- SOURCE: Ketubot 19a:4–6.
MODELING: Model evidentiary readiness, not the final disposition of the debt. Assume independent verification suffices under either account. -/

def lenient (p : Person) (admitted : Prop) (verified : Prop) := p=rav ∧ (admitted ∨ verified)

def strict (p : Person) (verified : Prop) := p=«rav-nachman-b-yaakov» ∧ verified

theorem disputedDocument (admitted : Prop) (verified : Prop) : lenient rav admitted verified ∧ ¬strict «rav-nachman-b-yaakov» verified ↔ admitted ∧ ¬verified := by
  unfold lenient strict at *
  grind

theorem whatVerificationChanges (admitted : Prop) (verified : Prop) : ¬verified → (¬(lenient rav admitted verified ↔ lenient rav admitted True) ↔ ¬admitted) ∧ ¬(strict «rav-nachman-b-yaakov» verified ↔ strict «rav-nachman-b-yaakov» True) := by
  unfold lenient strict at *
  grind

end Talmud.RatificationThreshold
