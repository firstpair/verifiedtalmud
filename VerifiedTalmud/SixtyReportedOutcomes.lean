import VerifiedTalmud.Catalog

namespace Talmud.SixtyReportedOutcomes
open Catalog

/- SOURCE: Bava Metzia 84b:6.
MODELING: Use only the narrative challenge involving sixty samples. Interpret the proposed sign as no contrary outcome under agreement and at least one otherwise. No diagnostic or empirical inference. -/

def test (total : Nat) (exceptions : Nat) (agreed : Prop) := total=60 ∧ exceptions≤total ∧ (agreed → exceptions=0) ∧ (¬agreed → 0<exceptions)

theorem entireCohort (total : Nat) (exceptions : Nat) (agreed : Prop) : test total exceptions agreed → (agreed ↔ total-exceptions=60) := by
  unfold test at *
  grind

theorem singleDeparture (total : Nat) (exceptions : Nat) (agreed : Prop) : test total exceptions agreed → total-exceptions=59 → ¬agreed ∧ exceptions=1 := by
  unfold test at *
  grind

end Talmud.SixtyReportedOutcomes
