import VerifiedTalmud.Catalog

namespace Talmud.AtonementExceptionsReading
open Catalog

/- SOURCE: Keritot 7a:18–19.
MODELING: Use the three stated exception classes of Rabbi's own account as distinguished by Abaye. Covenant denotes repudiating the covenant. Hold all other circumstances fixed. -/

def qualifies (p : Person) (repudiates : Prop) (disrespects : Prop) (covenant : Prop) (repents : Prop) := p=rabi ∧ (repents ∨ ¬(repudiates ∨ disrespects ∨ covenant))

def requireAll (repents : Prop) := repents

theorem widerAtonement (repudiates : Prop) (disrespects : Prop) (covenant : Prop) (repents : Prop) : qualifies rabi repudiates disrespects covenant repents ∧ ¬requireAll repents ↔ ¬repents ∧ ¬repudiates ∧ ¬disrespects ∧ ¬covenant := by
  unfold qualifies requireAll at *
  grind

theorem singleObstacle (repudiates : Prop) (disrespects : Prop) (repents : Prop) : ¬repudiates → ¬disrespects → (¬(qualifies rabi repudiates disrespects True repents ↔ qualifies rabi repudiates disrespects False repents) ↔ ¬repents) := by
  unfold qualifies at *
  grind

end Talmud.AtonementExceptionsReading
