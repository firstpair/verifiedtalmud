import VerifiedTalmud.Catalog

namespace Talmud.FirstWater
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:15.
MODELING: Read the reported challenge as questioning whether mandatory repetition after interruption fits calling the initial act optional. The bridge itself is under discussion. -/

def objection (p : Person) (repeatRequired : Prop) (interrupts : Prop) := p=«rabbi-yaakov-b-acha» ∧ (interrupts → repeatRequired)

def bridge (voluntary : Prop) (repeatRequired : Prop) := repeatRequired → ¬voluntary

theorem apparentConflict (voluntary : Prop) (repeatRequired : Prop) (interrupts : Prop) : objection «rabbi-yaakov-b-acha» repeatRequired interrupts → bridge voluntary repeatRequired → interrupts → ¬voluntary := by
  unfold objection bridge at *
  grind

theorem conditionalRequirement (voluntary : Prop) (interrupts : Prop) : voluntary → interrupts → objection «rabbi-yaakov-b-acha» True interrupts ∧ ¬bridge voluntary True := by
  unfold objection bridge at *
  grind

end Talmud.FirstWater
