import VerifiedTalmud.Catalog

namespace Talmud.RainMeetingPoint
open Catalog

/- SOURCE: Taanit 6b:15.
MODELING: Treat Rabbi Abbahu's figurative meeting as the threshold for the rain blessing. Distinguish it from the beginning of rainfall, without fixing a depth. -/

def blessing (p : Person) (meeting : Nat) (now : Nat) := p=«rabbi-abahu» ∧ meeting≤now

def rain (start : Nat) (now : Nat) := start≤now

theorem earlyRain (start : Nat) (meeting : Nat) (now : Nat) : rain start now ∧ ¬blessing «rabbi-abahu» meeting now ↔ start≤now ∧ now<meeting := by
  unfold blessing rain at *
  grind

theorem firstEligibleTick (meeting : Nat) (now : Nat) : ¬blessing «rabbi-abahu» meeting now ∧ blessing «rabbi-abahu» meeting (now+1) ↔ meeting=now+1 := by
  unfold blessing at *
  grind

end Talmud.RainMeetingPoint
