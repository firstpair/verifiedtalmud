import VerifiedTalmud.Catalog

namespace Talmud.DeferredPurityReading
open Catalog

/- SOURCE: Pesachim 15a:11–13.
MODELING: Represent Yose’s conceded case with an already impaired item and an impure partner. Treat the prospect of later vindication as a bar in the disputed extension only. No claim that later vindication occurs. -/

def concession (p : Person) (impaired : Prop) (otherImpure : Prop) (burn : Prop) := p=«rabbi-yose-b-chalafta» ∧ (impaired ∧ otherImpure → burn)

def objection (possiblePure : Prop) (burn : Prop) := possiblePure → ¬burn

theorem boundaryOfAnalogy (impaired : Prop) (otherImpure : Prop) (possiblePure : Prop) (burn : Prop) : concession «rabbi-yose-b-chalafta» impaired otherImpure burn → objection possiblePure burn → otherImpure → possiblePure → ¬impaired := by
  unfold concession objection at *
  grind

theorem twowayTest (impaired : Prop) (otherImpure : Prop) (possiblePure : Prop) : possiblePure → otherImpure → (concession «rabbi-yose-b-chalafta» impaired otherImpure False ∧ objection possiblePure False ↔ ¬impaired) := by
  unfold concession objection at *
  grind

end Talmud.DeferredPurityReading
