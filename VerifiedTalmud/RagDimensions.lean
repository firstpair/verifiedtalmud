import VerifiedTalmud.Catalog

namespace Talmud.RagDimensions
open Catalog

/- SOURCE: Niddah 60b:7.
MODELING: Use a rectangular three-by-three fit without rotation beyond exchanging sides. This tests the specified reason for purity only. -/

def small (p : Person) (width : Nat) (height : Nat) := p=«rabbi-nehemiyah» ∧ ¬(3≤width ∧ 3≤height)

theorem areaInsufficient (height : Nat) : height≥9 → small «rabbi-nehemiyah» 1 height ∧ 9≤1*height := by
  unfold small at *
  grind

theorem whichChangeMatters (width : Nat) (height : Nat) : small «rabbi-nehemiyah» width height → (¬small «rabbi-nehemiyah» (width+1) height ↔ width=2 ∧ 3≤height) := by
  unfold small at *
  grind

end Talmud.RagDimensions
