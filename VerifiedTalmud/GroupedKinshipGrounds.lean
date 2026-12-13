import VerifiedTalmud.Catalog

namespace Talmud.GroupedKinshipGrounds
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:14.
MODELING: Use binary indicators for the three proposed grounds. Rabbi Abbahu groups overlapping grounds under one class. Count categories, not sanctions. -/

def grouped (p : Person) (firstKin : Nat) (secondKin : Nat) (thirdKin : Nat) (classes : Nat) := p=«rabbi-abahu» ∧ firstKin≤1 ∧ secondKin≤1 ∧ thirdKin≤1 ∧ (classes=0 ∧ firstKin+secondKin+thirdKin=0 ∨ classes=1 ∧ 0<firstKin+secondKin+thirdKin)

theorem overlapDetected (firstKin : Nat) (secondKin : Nat) (thirdKin : Nat) (classes : Nat) : grouped «rabbi-abahu» firstKin secondKin thirdKin classes → (classes<firstKin+secondKin+thirdKin ↔ 2≤firstKin+secondKin+thirdKin) := by
  unfold grouped at *
  grind

theorem largestOvercount (firstKin : Nat) (secondKin : Nat) (thirdKin : Nat) (classes : Nat) : grouped «rabbi-abahu» firstKin secondKin thirdKin classes → (firstKin+secondKin+thirdKin=classes+2 ↔ firstKin=1 ∧ secondKin=1 ∧ thirdKin=1) := by
  unfold grouped at *
  grind

end Talmud.GroupedKinshipGrounds
