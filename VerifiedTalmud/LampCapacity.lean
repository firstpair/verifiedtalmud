import VerifiedTalmud.Catalog

namespace Talmud.LampCapacity
open Catalog

/- SOURCE: Beitzah 32a:12–13.
MODELING: Abaye proposes distinguishing a lamp from pots by an inability to hold anything. The response adduces small coins. Keep receptivity separate from a further completion condition. -/

def objection (p : Person) (coins : Prop) (otherUse : Prop) := p=abaye ∧ ¬(coins ∨ otherUse)

def completeVessel (coins : Prop) (otherUse : Prop) (finished : Prop) := finished ∧ (coins ∨ otherUse)

theorem remainingObstacle (coins : Prop) (otherUse : Prop) (finished : Prop) : coins → ¬objection abaye coins otherUse ∧ (completeVessel coins otherUse finished ↔ finished) := by
  unfold objection completeVessel at *
  grind

theorem capacityWithoutCompletion (coins : Prop) (otherUse : Prop) (finished : Prop) : ¬objection abaye coins otherUse ∧ ¬completeVessel coins otherUse finished ↔ ¬finished ∧ (coins ∨ otherUse) := by
  unfold objection completeVessel at *
  grind

end Talmud.LampCapacity
