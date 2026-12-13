import VerifiedTalmud.Catalog

namespace Talmud.ConsecutivePreparation
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:1:6.
MODELING: The preparation argument for Wednesday. Number weekdays from Sunday as one, with preparation starting after the previous Sabbath. Count whole days. -/

def plan (wedding : Nat) (days : Nat) := wedding=days+1 ∧ days≥3

theorem earliestDate (wedding : Nat) (days : Nat) : plan wedding days → wedding≥4 := by
  unfold plan at *
  grind

theorem earliestArrangement (wedding : Nat) (days : Nat) : plan wedding days → (wedding=4 ↔ days=3) := by
  unfold plan at *
  grind

end Talmud.ConsecutivePreparation
