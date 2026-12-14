import VerifiedTalmud.Catalog

namespace Talmud.IntentReading
open Catalog

/- SOURCE: Chullin 15a:6–7.
MODELING: Represent the questioned restriction to intentional conduct under Meir and compare the unconditional same-day restriction invoked in the analogy. No final attribution. -/

def proposal (p : Person) (intentional : Prop) (noEating : Prop) := p=«rabbi-meir» ∧ (intentional → noEating)

def analogy (noEating : Prop) := noEating

theorem missingCase (intentional : Prop) (noEating : Prop) : proposal «rabbi-meir» intentional noEating ∧ ¬analogy noEating ↔ ¬intentional ∧ ¬noEating := by
  unfold proposal analogy at *
  grind

theorem uniformity (noEating : Prop) : (∀ b : Prop, proposal «rabbi-meir» b noEating) ↔ analogy noEating := by
  unfold proposal analogy
  constructor
  · intro h; have t := h True; grind
  · grind

end Talmud.IntentReading
