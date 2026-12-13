import VerifiedTalmud.Catalog

namespace Talmud.CourtThresholds
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:2:11.
MODELING: Shimon ben Elazar reports competing court thresholds. Restrict to blood and take a half-log as two quarter-logs in common units. -/

def lower (p : Person) (amount : Nat) (quarter : Nat) := p=«rabbi-shimon-b-elazar» ∧ quarter≤amount

def upper (amount : Nat) (quarter : Nat) := 2*quarter≤amount

theorem disputedBand (amount : Nat) (quarter : Nat) : lower «rabbi-shimon-b-elazar» amount quarter ∧ ¬upper amount quarter ↔ quarter≤amount ∧ amount<quarter+quarter := by
  unfold lower upper at *
  grind

theorem afterAddition (amount : Nat) (quarter : Nat) : lower «rabbi-shimon-b-elazar» amount quarter ↔ upper (amount+quarter) quarter := by
  unfold lower upper at *
  grind

end Talmud.CourtThresholds
