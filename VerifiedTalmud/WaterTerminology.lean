import VerifiedTalmud.Catalog

namespace Talmud.WaterTerminology
open Catalog

/- SOURCE: Chullin 105a:13–14.
MODELING: Model the reconciliation by distinguishing a relative label above discretionary use from a narrower rank. Assume the initial practice lies between the other two. -/

def ranking (middle : Nat) (first : Nat) (last : Nat) := middle<first ∧ first<last

def coarse (middle : Nat) (first : Nat) (last : Nat) := middle<first ∧ middle<last

theorem relativeObligation (middle : Nat) (first : Nat) (last : Nat) : ranking middle first last → coarse middle first last ∧ 2≤last-middle := by
  unfold ranking coarse at *
  grind

theorem informationLost (middle : Nat) (first : Nat) (last : Nat) : ranking middle first last → coarse middle last first ∧ ¬ranking middle last first := by
  unfold ranking coarse at *
  grind

end Talmud.WaterTerminology
