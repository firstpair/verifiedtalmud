import VerifiedTalmud.Catalog

namespace Talmud.CrossDomainPartition
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 10:5:2.
MODELING: Keep ordinary movement and cross-domain unlocking as separate tests. Proposed means permission to unlock. Meir's partition is necessary. Movement is measured in cubits and height in handbreadths. -/

def movement (distance : Nat) := distance≤4

def unlock (p : Person) (height : Nat) (proposed : Prop) := p=«rabbi-meir» ∧ (proposed → height≥10)

theorem failureOfTransfer (distance : Nat) (height : Nat) (proposed : Prop) : movement distance → height<10 → unlock «rabbi-meir» height proposed → ¬(movement distance → proposed) := by
  unfold movement unlock at *
  grind

theorem independentConstraints (height : Nat) (proposed : Prop) : unlock «rabbi-meir» height proposed → proposed → height≥10 ∧ movement 4 ∧ ¬movement 5 := by
  unfold movement unlock at *
  grind

end Talmud.CrossDomainPartition
