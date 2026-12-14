import VerifiedTalmud.Catalog

namespace Talmud.InclinedScroll
open Catalog

/- SOURCE: Eruvin 98a:15–17.
MODELING: Use the inclined-wall explanation and the objection based on Yehuda’s raised scroll. Fix the relevant low height. Treat attribution of the two bracketed speakers as uncertain. -/

def wall (tilted : Prop) (resting : Prop) := tilted → resting

def bar (resting : Prop) (roll : Prop) := resting → ¬roll

def permission (p : Person) (raised : Prop) (roll : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (raised → roll)

theorem scopeCollision (tilted : Prop) (resting : Prop) (raised : Prop) (roll : Prop) : wall tilted resting → bar resting roll → permission «rabbi-yehudah-b-ilai» raised roll → raised → ¬tilted := by
  unfold wall bar permission at *
  grind

theorem whereRepairBelongs (tilted : Prop) (resting : Prop) (raised : Prop) (roll : Prop) : tilted → raised → wall tilted resting → ¬(bar resting roll ∧ permission «rabbi-yehudah-b-ilai» raised roll) := by
  unfold wall bar permission at *
  grind

end Talmud.InclinedScroll
