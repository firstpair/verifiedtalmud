import VerifiedTalmud.Catalog

namespace Talmud.DisputedSignatures
open Catalog

/- SOURCE: Ketubot 19b:9–11.
MODELING: Test the two independent authentication routes for a deceased pair's signatures. Do not infer collectibility from rejection of a challenge without an additional premise. -/

def rule (outsideWitness : Prop) (otherRecord : Prop) (credible : Prop) := credible ↔ ¬outsideWitness ∧ ¬otherRecord

def inference (credible : Prop) (collect : Prop) := ¬credible → collect

theorem alternativeAuthentication (outsideWitness : Prop) (otherRecord : Prop) (credible : Prop) : rule outsideWitness otherRecord credible → (¬credible ↔ outsideWitness ∨ otherRecord) := by
  unfold rule at *
  grind

theorem extraStep (outsideWitness : Prop) (otherRecord : Prop) (credible : Prop) (collect : Prop) : rule outsideWitness otherRecord credible → (¬inference credible collect ↔ (outsideWitness ∨ otherRecord) ∧ ¬collect) := by
  unfold rule inference at *
  grind

end Talmud.DisputedSignatures
