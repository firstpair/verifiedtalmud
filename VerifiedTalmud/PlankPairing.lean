import VerifiedTalmud.Catalog

namespace Talmud.PlankPairing
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 12:3:1.
MODELING: Model Yose’s pairing rationale by giving each fully marked pair two distinct planks and allowing at most one unpaired marked plank. -/

def inventory (p : Person) (pairs : Nat) (marked : Nat) (leftover : Nat) := p=«rabbi-yose-b-chalafta» ∧ marked=2*pairs+leftover ∧ leftover≤1

theorem uniqueQuotient (pairs : Nat) (marked : Nat) (leftover : Nat) (other : Nat) (spare : Nat) : inventory «rabbi-yose-b-chalafta» pairs marked leftover → inventory «rabbi-yose-b-chalafta» other marked spare → pairs=other := by
  unfold inventory at *
  grind

theorem completionTick (pairs : Nat) (marked : Nat) (leftover : Nat) : inventory «rabbi-yose-b-chalafta» pairs marked leftover → (inventory «rabbi-yose-b-chalafta» (pairs+1) (marked+1) 0 ↔ leftover=1) := by
  unfold inventory at *
  grind

end Talmud.PlankPairing
