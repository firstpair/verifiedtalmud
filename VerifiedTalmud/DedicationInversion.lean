import VerifiedTalmud.Catalog

namespace Talmud.DedicationInversion
open Catalog

/- SOURCE: Arakhin 29a:9–10.
MODELING: Compare Rav’s attribution with the audience’s reversed version. Each flag says whether the named individual rather than the collective carries the selected result in that version. -/

def inversion (p : Person) (usualIndividual : Prop) (ravIndividual : Prop) := p=rav ∧ (usualIndividual ↔ ¬ravIndividual)

theorem majorityReconciliation (usualIndividual : Prop) (ravIndividual : Prop) : inversion rav usualIndividual ravIndividual → (¬ravIndividual ↔ usualIndividual) := by
  unfold inversion at *
  grind

theorem noFixedAttribution (usualIndividual : Prop) (ravIndividual : Prop) : inversion rav usualIndividual ravIndividual → ¬(usualIndividual ↔ ravIndividual) := by
  unfold inversion at *
  grind

end Talmud.DedicationInversion
