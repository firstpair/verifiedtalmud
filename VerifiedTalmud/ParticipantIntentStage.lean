import VerifiedTalmud.Catalog

namespace Talmud.ParticipantIntentStage
open Catalog

/- SOURCE: Pesachim 78b:17–18.
MODELING: In the stated baraita distinguish a proper initial designation from later intent. The reply makes the later stage irrelevant to this particular requirement. Other conditions are fixed. -/

def both (earliest : Prop) (later : Prop) := earliest ∧ later

def limited (earliest : Prop) := earliest

theorem contrastWitness (earliest : Prop) (later : Prop) : limited earliest ∧ ¬both earliest later ↔ earliest ∧ ¬later := by
  unfold both limited at *
  grind

theorem asymmetricCorrection (earliest : Prop) (later : Prop) : ¬(earliest ↔ later) → ¬(limited earliest ↔ limited later) ∧ (both earliest later ↔ both later earliest) := by
  unfold both limited at *
  grind

end Talmud.ParticipantIntentStage
