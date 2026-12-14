import VerifiedTalmud.Catalog

namespace Talmud.DistinctReporters
open Catalog

/- SOURCE: Sanhedrin 30b:9–11.
MODELING: Apply Abaye’s proposed inference from naming a ruling to the first account only. Encode Rav’s concession report separately. No historical preference between them is inferred. -/

def inference (p : Person) (namedRule : Prop) (disputeA : Prop) := p=abaye ∧ (namedRule → disputeA)

def concession (p : Person) (disputeB : Prop) := p=rav ∧ ¬disputeB

theorem incompatibleIdentification (namedRule : Prop) (disputeA : Prop) (disputeB : Prop) : inference abaye namedRule disputeA → concession rav disputeB → namedRule → ¬(disputeA ↔ disputeB) := by
  unfold inference concession at *
  grind

theorem consistencyWithDistinctAssessments (namedRule : Prop) (disputeA : Prop) (disputeB : Prop) : (inference abaye True True ∧ concession rav False) ∧ (inference abaye namedRule disputeA → concession rav disputeB → namedRule → disputeA ∧ ¬disputeB) := by
  unfold inference concession at *
  grind

end Talmud.DistinctReporters
