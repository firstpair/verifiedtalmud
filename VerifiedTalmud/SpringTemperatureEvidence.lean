import VerifiedTalmud.Catalog

namespace Talmud.SpringTemperatureEvidence
open Catalog

/- SOURCE: Pesachim 94b:5.
MODELING: Analyze Rabbi's preference by testing the suggested bridge between warmer springs and passage below the earth. This is an ancient inference only. -/

def observation (p : Person) (night : Prop) (hot : Prop) := p=rabi ∧ (hot ↔ night)

def bridge (hot : Prop) (underGround : Prop) := hot → underGround

theorem inferenceAtNight (night : Prop) (hot : Prop) (underGround : Prop) : observation rabi night hot → bridge hot underGround → night → underGround := by
  unfold observation bridge at *
  grind

theorem limitOfTheEvidence (night : Prop) (hot : Prop) : observation rabi night hot → ¬night → bridge hot True ∧ bridge hot False := by
  unfold observation bridge at *
  grind

end Talmud.SpringTemperatureEvidence
