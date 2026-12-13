import VerifiedTalmud.Catalog

namespace Talmud.PartitionCubitReading
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 5:1:9.
MODELING: Ila’s one-cubit separator and the cited twenty and forty measurements. Test alternative allocations within a combined sixty, taking one cubit from the attributed room. No resolution of the dispute. -/

def allocation (p : Person) (inner : Nat) (outer : Nat) (divider : Nat) := p=«rabbi-ila-jerusalem» ∧ divider=1 ∧ ((inner+divider=20 ∧ outer=40) ∨ (inner=20 ∧ outer+divider=40))

theorem sharedClearSpace (inner : Nat) (outer : Nat) (divider : Nat) : allocation «rabbi-ila-jerusalem» inner outer divider → inner+outer=59 := by
  unfold allocation at *
  grind

theorem determineSide (inner : Nat) (outer : Nat) (divider : Nat) : allocation «rabbi-ila-jerusalem» inner outer divider → (inner=20 ↔ outer=39) := by
  unfold allocation at *
  grind

end Talmud.PartitionCubitReading
