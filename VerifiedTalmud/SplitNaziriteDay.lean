import VerifiedTalmud.Catalog

namespace Talmud.SplitNaziriteDay
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 3:5:6.
MODELING: Use the question about joining counts held under distinct vows. Compare pooled and separate two-day tests without deciding the question or fixing twilight. -/

def joint (own : Nat) (son : Nat) := own+son≥2

def separateTest (own : Nat) (son : Nat) := own≥2 ∨ son≥2

theorem uniqueObstruction (own : Nat) (son : Nat) : joint own son ∧ ¬separateTest own son ↔ own=1 ∧ son=1 := by
  unfold joint separateTest at *
  grind

theorem thirdCredit (own : Nat) (son : Nat) : own+son≥3 → separateTest own son := by
  unfold separateTest at *
  grind

end Talmud.SplitNaziriteDay
