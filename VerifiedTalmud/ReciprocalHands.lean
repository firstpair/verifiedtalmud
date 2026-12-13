import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalHands
open Catalog

/- SOURCE: Makkot 18b:13–14.
MODELING: Separate the two directions of the hand analogy. Keep the explicit priest of first fruits and owner of peace offerings as the initial witnesses. -/

def textual (basketPriest : Prop) (peaceOwner : Prop) := basketPriest ∧ peaceOwner

def transfer (basketPriest : Prop) (basketOwner : Prop) (peacePriest : Prop) (peaceOwner : Prop) := (basketPriest → peacePriest) ∧ (peaceOwner → basketOwner)

theorem jointParticipation (basketPriest : Prop) (basketOwner : Prop) (peacePriest : Prop) (peaceOwner : Prop) : textual basketPriest peaceOwner → transfer basketPriest basketOwner peacePriest peaceOwner → (basketPriest ∧ basketOwner) ∧ (peacePriest ∧ peaceOwner) := by
  unfold textual transfer at *
  grind

theorem missingParticipation (basketPriest : Prop) (basketOwner : Prop) (peacePriest : Prop) (peaceOwner : Prop) : textual basketPriest peaceOwner → (¬transfer basketPriest basketOwner peacePriest peaceOwner ↔ ¬peacePriest ∨ ¬basketOwner) := by
  unfold textual transfer at *
  grind

end Talmud.ReciprocalHands
