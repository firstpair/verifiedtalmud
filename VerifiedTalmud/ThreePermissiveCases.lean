import VerifiedTalmud.Catalog

namespace Talmud.ThreePermissiveCases
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 3:4:3.
MODELING: Count court permissions in the three cited matters only. Yudan's answer denies court agreement in the divorce case. OtherCount records joint permissions among oil and the remaining matter. -/

def label (otherCount : Nat) (divorce : Prop) := (divorce ∧ 3≤otherCount+1) ∨ (¬divorce ∧ 3≤otherCount)

theorem thresholdAmongThree (otherCount : Nat) (divorce : Prop) : otherCount≤2 → (label otherCount divorce ↔ divorce ∧ otherCount=2) := by
  unfold label at *
  grind

theorem pivotalCase (otherCount : Nat) : ¬(label otherCount True ↔ label otherCount False) ↔ otherCount=2 := by
  unfold label at *
  grind

end Talmud.ThreePermissiveCases
