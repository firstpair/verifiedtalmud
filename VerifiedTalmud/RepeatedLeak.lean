import VerifiedTalmud.Catalog

namespace Talmud.RepeatedLeak
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:1:8.
MODELING: The repeated emptying example with two successive fills and one complete emptying between them. Count collected volume in fixed units. -/

def twice (capacity : Nat) (first : Nat) (second : Nat) (volume : Nat) := first≤capacity ∧ second≤capacity ∧ first+second=volume

theorem doubleCapacity (capacity : Nat) (first : Nat) (second : Nat) (volume : Nat) : twice capacity first second volume → volume≤2*capacity ∧ (volume=2*capacity ↔ first=capacity ∧ second=capacity) := by
  unfold twice at *
  grind

theorem reuseBenefit (capacity : Nat) (first : Nat) (second : Nat) (volume : Nat) : twice capacity first second volume → first=capacity → (capacity<volume ↔ 0<second) := by
  unfold twice at *
  grind

end Talmud.RepeatedLeak
