import VerifiedTalmud.Catalog

namespace Talmud.InheritedGrowth
open Catalog

/- SOURCE: Bava Batra 123b:11–12.
MODELING: Apply the stated double portion to automatic gain in the grazing illustration. Assume only a firstborn and one ordinary heir and no upkeep deductions. The paragraph ends mid-explanation. -/

def division (gain : Nat) (ordinary : Nat) (eldest : Nat) := eldest=2*ordinary ∧ gain=eldest+ordinary

theorem threeShares (gain : Nat) (ordinary : Nat) (eldest : Nat) : division gain ordinary eldest → gain=3*ordinary ∧ 3*eldest=2*gain := by
  unfold division at *
  grind

theorem advantage (gain : Nat) (ordinary : Nat) (eldest : Nat) : division gain ordinary eldest → eldest-ordinary=ordinary ∧ (eldest>ordinary ↔ gain>0) := by
  unfold division at *
  grind

end Talmud.InheritedGrowth
