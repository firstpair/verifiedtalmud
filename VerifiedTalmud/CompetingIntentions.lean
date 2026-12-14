import VerifiedTalmud.Catalog

namespace Talmud.CompetingIntentions
open Catalog

/- SOURCE: Zevachim 36b:6–7.
MODELING: Use the two reported classifications from Huna's objection. Time means the later intent concerns time rather than place. Liability refers only to the exceptional consequence, not invalidity. -/

def table (p : Person) (delayed : Prop) (time : Prop) (liable : Prop) := p=«rav-huna» ∧ (delayed → ¬liable) ∧ (¬delayed → (liable ↔ time))

theorem positiveEvidence (delayed : Prop) (time : Prop) (liable : Prop) : table «rav-huna» delayed time liable → (liable ↔ ¬delayed ∧ time) := by
  unfold table at *
  grind

theorem maskedDifference (delayed : Prop) (time : Prop) (liable : Prop) : table «rav-huna» delayed time liable → ∀ b : Prop, table «rav-huna» delayed (¬time) b → (¬(liable ↔ b) ↔ ¬delayed) := by
  unfold table at *
  grind

end Talmud.CompetingIntentions
