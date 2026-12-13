import VerifiedTalmud.Catalog

namespace Talmud.LadderContexts
open Catalog

/- SOURCE: Eruvin 59b:13–14.
MODELING: Rabba’s broad ladder-as-entrance answer and Nahman’s contextual reply. Gate denotes an actual entrance on the other side. -/

def first (p : Person) (gate : Prop) (ladder : Prop) := p=«rabbah-b-nachmani» ∧ gate ∧ ladder

def second (p : Person) (gate : Prop) (ladder : Prop) (courtyards : Prop) := p=«rav-nachman-b-yaakov» ∧ gate ∧ ladder ∧ courtyards

theorem publicEnd (gate : Prop) (ladder : Prop) (courtyards : Prop) : first «rabbah-b-nachmani» gate ladder ∧ ¬second «rav-nachman-b-yaakov» gate ladder courtyards ↔ gate ∧ ladder ∧ ¬courtyards := by
  unfold first second at *
  grind

theorem commonUse (gate : Prop) (ladder : Prop) (courtyards : Prop) : courtyards → (first «rabbah-b-nachmani» gate ladder ↔ second «rav-nachman-b-yaakov» gate ladder courtyards) := by
  unfold first second at *
  grind

end Talmud.LadderContexts
