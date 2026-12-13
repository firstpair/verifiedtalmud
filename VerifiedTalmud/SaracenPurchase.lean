import VerifiedTalmud.Catalog

namespace Talmud.SaracenPurchase
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 5:10:3.
MODELING: In Pinhas's diagnostic case take eating to select the sowing and eating version. Make no prediction for an unseen purchase. -/

def diagnostic (p : Person) (eating : Prop) (witnessed : Prop) (permitted : Prop) := p=«rabbi-pinchas» ∧ (witnessed → (permitted ↔ eating))

theorem identifyingTheReading (eating : Prop) (witnessed : Prop) (permitted : Prop) : diagnostic «rabbi-pinchas» eating witnessed permitted → witnessed → ¬permitted → ¬eating := by
  unfold diagnostic at *
  grind

theorem valueOfObservation (eating : Prop) (witnessed : Prop) : diagnostic «rabbi-pinchas» eating witnessed True ∧ diagnostic «rabbi-pinchas» eating witnessed False ↔ ¬witnessed := by
  unfold diagnostic at *
  grind

end Talmud.SaracenPurchase
