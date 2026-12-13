import VerifiedTalmud.Catalog

namespace Talmud.ServantDisclosure
open Catalog

/- SOURCE: Bava Kamma 92b:6.
MODELING: Rava’s cited maxim applied to the servant’s self-disclosure, in ordinal speech positions. Compare only cases of possible later disclosure by others. -/

def firstSpeaker (p : Person) (own : Nat) (others : Nat) := p=rava ∧ own<others

theorem delayTolerance (own : Nat) (others : Nat) (delay : Nat) : firstSpeaker rava own others → (firstSpeaker rava (own+delay) others ↔ delay<others-own) := by
  unfold firstSpeaker at *
  grind

theorem commonShift (own : Nat) (others : Nat) (delay : Nat) : firstSpeaker rava own others ↔ firstSpeaker rava (own+delay) (others+delay) := by
  unfold firstSpeaker at *
  grind

end Talmud.ServantDisclosure
