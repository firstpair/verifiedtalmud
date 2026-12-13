import VerifiedTalmud.Catalog

namespace Talmud.PeaYear
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:5:1.
MODELING: Assume rooting no later than pod formation. Compare Simeon’s extension of the root test for large peas with the stated pod test. -/

def first (p : Person) (roots : Nat) (year : Nat) := p=«shimon-bar-yochai» ∧ roots<year

def second (pods : Nat) (year : Nat) := pods<year

theorem splitYear (roots : Nat) (pods : Nat) (year : Nat) : roots≤pods → (¬(first «shimon-bar-yochai» roots year ↔ second pods year) ↔ roots<year ∧ year≤pods) := by
  unfold first second at *
  grind

theorem earliestSplit (roots : Nat) (pods : Nat) : first «shimon-bar-yochai» roots (roots+1) ∧ ¬second pods (roots+1) ↔ roots<pods := by
  unfold first second at *
  grind

end Talmud.PeaYear
