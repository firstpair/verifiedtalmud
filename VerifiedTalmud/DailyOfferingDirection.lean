import VerifiedTalmud.Catalog

namespace Talmud.DailyOfferingDirection
open Catalog

/- SOURCE: Yoma 34b:1–3.
MODELING: Separate the direction of derivation from the independent evidence for its antecedent. Morning and afternoon stand for the two applications of the same textual requirement. -/

def forward (p : Person) (morning : Prop) (afternoon : Prop) := p=rabi ∧ (morning → afternoon)

def reverseRule (morning : Prop) (afternoon : Prop) := afternoon → morning

theorem oppositeDirections (morning : Prop) (afternoon : Prop) : forward rabi morning afternoon ∧ reverseRule morning afternoon ↔ (morning ↔ afternoon) := by
  unfold forward reverseRule at *
  grind

theorem importanceOfStartingEvidence (morning : Prop) : ¬morning → forward rabi morning False ∧ forward rabi morning True ∧ ¬reverseRule morning True := by
  unfold forward reverseRule at *
  grind

end Talmud.DailyOfferingDirection
