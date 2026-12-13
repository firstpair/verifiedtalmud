import VerifiedTalmud.Catalog

namespace Talmud.RopeGapBudget
open Catalog

/- SOURCE: Eruvin 16b:8–9.
MODELING: Use positive scaled handbreadths and three gaps, counting ground clearance. Combined rope thickness supplies the remainder of a ten-handbreadth partition. -/

def layout (scale : Nat) (low : Nat) (mid : Nat) (high : Nat) (ropes : Nat) := 0<scale ∧ low<3*scale ∧ mid<3*scale ∧ high<3*scale ∧ 10*scale≤low+mid+high+ropes

theorem strictLowerBound (scale : Nat) (low : Nat) (mid : Nat) (high : Nat) (ropes : Nat) : layout scale low mid high ropes → scale+3≤ropes := by
  unfold layout at *
  grind

theorem sharpness (scale : Nat) (low : Nat) (mid : Nat) (high : Nat) (ropes : Nat) : layout scale low mid high ropes → ropes=scale+3 → low+1=3*scale ∧ mid=low ∧ high=low := by
  unfold layout at *
  grind

end Talmud.RopeGapBudget
