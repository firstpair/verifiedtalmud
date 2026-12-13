import VerifiedTalmud.Catalog

namespace Talmud.ShipRestraint
open Catalog

/- SOURCE: Eruvin 43a:2–3.
MODELING: Test Rabba's agreement in motion against observations of voluntary restraint. Within the model an unrestrained participant exercises permission. -/

def behavior (p : Person) (moving : Prop) (allowed : Prop) (strict : Prop) (walked : Prop) := p=«rabbah-b-nachmani» ∧ (moving → allowed) ∧ (walked ↔ allowed ∧ ¬strict)

theorem observedRestraint (moving : Prop) (allowed : Prop) (strict : Prop) (walked : Prop) : behavior «rabbah-b-nachmani» moving allowed strict walked → moving → ¬walked → strict ∧ allowed := by
  unfold behavior at *
  grind

theorem possibleDisagreement (moving : Prop) (allowed : Prop) (strict : Prop) (walked : Prop) : behavior «rabbah-b-nachmani» moving allowed strict walked → ¬strict → ¬walked → ¬moving ∧ ¬allowed := by
  unfold behavior at *
  grind

end Talmud.ShipRestraint
