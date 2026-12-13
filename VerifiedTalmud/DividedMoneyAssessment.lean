import VerifiedTalmud.Catalog

namespace Talmud.DividedMoneyAssessment
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 1:2:1.
MODELING: For the monetary assessment in the closing example, compare a two-way division with a hypothetical third participant. Use whole zuz and no rounding. No assumption of divisibility in ordinary practice is needed. -/

def pair (first : Nat) (second : Nat) := first+second=200

def trio (first : Nat) (second : Nat) (third : Nat) := first+second+third=200

theorem equalSplit (first : Nat) (second : Nat) : pair first second → first=second → first=100 ∧ second<200 := by
  unfold pair at *
  grind

theorem integerObstruction (first : Nat) (second : Nat) (third : Nat) : trio first second third → ¬(first=second ∧ second=third) ∧ (67≤first ∨ 67≤second ∨ 67≤third) := by
  unfold trio at *
  grind

end Talmud.DividedMoneyAssessment
