import VerifiedTalmud.Catalog

namespace Talmud.SmallLivestock
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:4:1.
MODELING: Compare Meir’s listed means with a test also admitting pulling for small animals. Hold delivery for large animals fixed. No ruling about unlisted alternatives. -/

def listed (p : Person) (large : Prop) (delivery : Prop) (lift : Prop) := p=«rabbi-meir» ∧ ((large ∧ delivery) ∨ (¬large ∧ lift))

def expanded (large : Prop) (delivery : Prop) (lift : Prop) (pull : Prop) := (large ∧ delivery) ∨ (¬large ∧ (lift ∨ pull))

theorem additionalAcquisitions (large : Prop) (delivery : Prop) (lift : Prop) (pull : Prop) : expanded large delivery lift pull ∧ ¬listed «rabbi-meir» large delivery lift ↔ ¬large ∧ ¬lift ∧ pull := by
  unfold listed expanded at *
  grind

theorem redundantMethod (large : Prop) (delivery : Prop) (lift : Prop) (pull : Prop) : (pull → lift) → (listed «rabbi-meir» large delivery lift ↔ expanded large delivery lift pull) := by
  unfold listed expanded at *
  grind

end Talmud.SmallLivestock
