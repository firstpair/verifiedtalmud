import VerifiedTalmud.Catalog

namespace Talmud.OathOfferingCap
open Catalog

/- SOURCE: Shevuot 25b:13–14.
MODELING: Represent the two proposed heads by counts credited to one oath, applying Abaye’s ceiling without deciding whether a second legal category exists. -/

def ceiling (p : Person) (testimony : Nat) (utterance : Nat) := p=abaye ∧ testimony+utterance≤1

theorem allocation (testimony : Nat) (utterance : Nat) : ceiling abaye testimony utterance → 0<testimony → testimony=1 ∧ utterance=0 := by
  unfold ceiling at *
  grind

theorem exactAlternatives (testimony : Nat) (utterance : Nat) : 0<testimony+utterance → (ceiling abaye testimony utterance ↔ (testimony=1 ∧ utterance=0) ∨ (testimony=0 ∧ utterance=1)) := by
  unfold ceiling at *
  grind

end Talmud.OathOfferingCap
