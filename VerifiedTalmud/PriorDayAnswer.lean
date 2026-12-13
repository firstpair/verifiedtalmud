import VerifiedTalmud.Catalog

namespace Talmud.PriorDayAnswer
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:4:5.
MODELING: Model possible explanations for immersion on the fast without a prohibited act that day. Contrast the forgotten prior obligation with Huna's dream case. Forgetfulness is questioned, not asserted. -/

def restricted (p : Person) (prior : Prop) (forgot : Prop) := p=«rabbi-yehoshua-b-levi» ∧ prior ∧ forgot

def extended (p : Person) (prior : Prop) (forgot : Prop) (dream : Prop) := p=«rav-huna» ∧ ((prior ∧ forgot) ∨ dream)

theorem ifForgettingIsExcluded (prior : Prop) (forgot : Prop) (dream : Prop) : ¬forgot → ¬restricted «rabbi-yehoshua-b-levi» prior forgot ∧ (extended «rav-huna» prior forgot dream ↔ dream) := by
  unfold restricted extended at *
  grind

theorem ambiguousObservation (prior : Prop) (forgot : Prop) : restricted «rabbi-yehoshua-b-levi» prior forgot → extended «rav-huna» prior forgot True ∧ extended «rav-huna» prior forgot False := by
  unfold restricted extended at *
  grind

end Talmud.PriorDayAnswer
