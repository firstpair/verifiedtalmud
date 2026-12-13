import VerifiedTalmud.Catalog

namespace Talmud.CompensationBar
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 7:1:14.
MODELING: Compare the financial consequence in the example involving loss of grain on a Festival. Include Meir's compatibility of payment with the lesser sanction in the comparison. Other grounds held fixed. -/

def compatible (p : Person) (excision : Prop) := p=«rabbi-meir» ∧ ¬excision

def stricter (excision : Prop) (otherPenalty : Prop) := ¬excision ∧ ¬otherPenalty

theorem discriminatingExample (excision : Prop) (otherPenalty : Prop) : compatible «rabbi-meir» excision ∧ ¬stricter excision otherPenalty ↔ otherPenalty ∧ ¬excision := by
  unfold compatible stricter at *
  grind

theorem holdingPaymentFixed (excision : Prop) (otherPenalty : Prop) : ¬stricter excision otherPenalty → (¬compatible «rabbi-meir» excision ↔ excision) := by
  unfold compatible stricter at *
  grind

end Talmud.CompensationBar
