import VerifiedTalmud.Catalog

namespace Talmud.CaveCompletesHouse
open Catalog

/- SOURCE: Eruvin 55b:12–13.
MODELING: Model Abaye’s building interpretation with a minimal depth for a structure already of sufficient width. Assume the cave completes the depth contiguously behind a positive constructed part. -/

def useful (p : Person) (frontage : Nat) (cave : Nat) (need : Nat) := p=abaye ∧ 0<frontage ∧ frontage<need ∧ need≤frontage+cave

theorem requiredAddition (frontage : Nat) (cave : Nat) (need : Nat) : useful abaye frontage cave need → 0<need-frontage ∧ need-frontage≤cave := by
  unfold useful at *
  grind

theorem minimalContribution (frontage : Nat) (cave : Nat) (need : Nat) : useful abaye frontage cave need → (¬useful abaye frontage (cave-1) need ↔ frontage+cave=need) := by
  unfold useful at *
  grind

end Talmud.CaveCompletesHouse
