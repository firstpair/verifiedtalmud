import VerifiedTalmud.Catalog

namespace Talmud.PartyRecognition
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:2:6.
MODELING: Contrast Abba's both-party requirement with Ila's relevant-party requirement for a bill or receipt. Hold the proposed location restrictions fixed. -/

def both (husband : Prop) (wife : Prop) := husband ∧ wife

def limited (p : Person) (husband : Prop) (wife : Prop) (bill : Prop) := p=«rabbi-ila-jerusalem» ∧ ((bill ∧ husband) ∨ (¬bill ∧ wife))

theorem selectingADocument (husband : Prop) (wife : Prop) (bill : Prop) : ¬(husband ↔ wife) → (limited «rabbi-ila-jerusalem» husband wife bill ↔ (bill ↔ husband)) := by
  unfold limited at *
  grind

theorem recoveringTheStrongerRule (husband : Prop) (wife : Prop) : limited «rabbi-ila-jerusalem» husband wife True ∧ limited «rabbi-ila-jerusalem» husband wife False ↔ both husband wife := by
  unfold both limited at *
  grind

end Talmud.PartyRecognition
