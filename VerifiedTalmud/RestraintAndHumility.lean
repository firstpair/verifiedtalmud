import VerifiedTalmud.Catalog

namespace Talmud.RestraintAndHumility
open Catalog

/- SOURCE: Chullin 89a:9.
MODELING: Compare the two reported necessary grounds for endurance as homiletic claims. Do not infer that both qualities are attributed to one person. -/

def first (world : Prop) (restraint : Prop) := world → restraint

def second (p : Person) (world : Prop) (humility : Prop) := p=«rabbi-abahu» ∧ (world → humility)

theorem jointConditions (world : Prop) (restraint : Prop) (humility : Prop) : first world restraint → second «rabbi-abahu» world humility → ¬(restraint ∧ humility) → ¬world := by
  unfold first second at *
  grind

theorem separation (world : Prop) (restraint : Prop) (humility : Prop) : ¬(first world restraint ↔ second «rabbi-abahu» world humility) ↔ world ∧ ¬(restraint ↔ humility) := by
  unfold first second at *
  grind

end Talmud.RestraintAndHumility
