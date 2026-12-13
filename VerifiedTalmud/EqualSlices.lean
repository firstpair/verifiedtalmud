import VerifiedTalmud.Catalog

namespace Talmud.EqualSlices
open Catalog

/- SOURCE: Eruvin 81a:5–6.
MODELING: Distinguish the questioner’s assumption that equal slices avert present resentment from Ashi’s concern about relapse. -/

def premise (allSlices : Prop) (currentRisk : Prop) := allSlices → ¬currentRisk

def objection (p : Person) (currentRisk : Prop) (futureRisk : Prop) := p=«rav-ashi» ∧ (currentRisk ∨ futureRisk)

theorem stillContested (allSlices : Prop) (currentRisk : Prop) (futureRisk : Prop) : premise allSlices currentRisk → allSlices → (objection «rav-ashi» currentRisk futureRisk ↔ futureRisk) := by
  unfold premise objection at *
  grind

theorem whatFollows (allSlices : Prop) (currentRisk : Prop) (futureRisk : Prop) : premise allSlices currentRisk → objection «rav-ashi» currentRisk futureRisk → ¬futureRisk → ¬allSlices := by
  unfold premise objection at *
  grind

end Talmud.EqualSlices
