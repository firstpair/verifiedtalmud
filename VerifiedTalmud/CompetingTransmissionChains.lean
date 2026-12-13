import VerifiedTalmud.Catalog

namespace Talmud.CompetingTransmissionChains
open Catalog

/- SOURCE: Chullin 19a:2–3.
MODELING: Track the three alternative sources of the tradition cited by Nahman, not three independent attestations. Each flag stands for that chain being the reported route. -/

def exclusive (johanan : Prop) (hanina : Prop) (levi : Prop) := (johanan ∨ hanina ∨ levi) ∧ ¬(johanan ∧ hanina) ∧ ¬(johanan ∧ levi) ∧ ¬(hanina ∧ levi)

def tradition (p : Person) (johanan : Prop) (hanina : Prop) (levi : Prop) (reported : Prop) := p=«rav-nachman-b-yaakov» ∧ ((johanan ∨ hanina ∨ levi) → reported)

theorem lastAlternative (johanan : Prop) (hanina : Prop) (levi : Prop) (reported : Prop) : exclusive johanan hanina levi → tradition «rav-nachman-b-yaakov» johanan hanina levi reported → ¬johanan → ¬hanina → levi ∧ reported := by
  unfold exclusive tradition at *
  grind

theorem noUniqueChain (reported : Prop) : reported → exclusive True False False ∧ exclusive False False True ∧ tradition «rav-nachman-b-yaakov» True False False reported ∧ tradition «rav-nachman-b-yaakov» False False True reported := by
  unfold exclusive tradition at *
  grind

end Talmud.CompetingTransmissionChains
