import VerifiedTalmud.Catalog

namespace Talmud.DatesAndMarketability
open Catalog

/- SOURCE: Eruvin 29b:8–10.
MODELING: Scale the illustrative one-to-four prices linearly. Compare Yosef's equal measure reading with Abaye's equal value and greater demand. Count payment in zuz. -/

def volume (p : Person) (measures : Nat) (paid : Nat) := p=«rav-yosef-b-chiyya» ∧ paid=4*measures

def value (p : Person) (measures : Nat) (paid : Nat) (sought : Prop) := p=abaye ∧ paid=measures ∧ sought

theorem incompatiblePayments (measures : Nat) (paid : Nat) (sought : Prop) : 0<measures → volume «rav-yosef-b-chiyya» measures paid → ¬value abaye measures paid sought := by
  unfold volume value at *
  grind

theorem sizeOfPremium (measures : Nat) (paid : Nat) (sought : Prop) : (volume «rav-yosef-b-chiyya» measures paid → paid-measures=3*measures) ∧ (value abaye measures paid sought → paid-measures=0) := by
  unfold volume value at *
  grind

end Talmud.DatesAndMarketability
