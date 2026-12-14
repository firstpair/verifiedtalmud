import VerifiedTalmud.Catalog

namespace Talmud.SpringGrowth
open Catalog

/- SOURCE: Yoma 78a:1.
MODELING: Read the envisioned increasing stream through a strictly intermediate stage. River denotes the level attained at the doorway. No literal rates or location inferred from the English gloss. -/

def growth (initial : Nat) (middle : Nat) (finalFlow : Nat) (river : Nat) := initial<middle ∧ middle<finalFlow ∧ finalFlow=river

theorem roomToRise (initial : Nat) (middle : Nat) (finalFlow : Nat) (river : Nat) : growth initial middle finalFlow river → initial+2≤river := by
  unfold growth at *
  grind

theorem smallestProgression (initial : Nat) (middle : Nat) (finalFlow : Nat) (river : Nat) : growth initial middle finalFlow river → river=initial+2 → middle=initial+1 := by
  unfold growth at *
  grind

end Talmud.SpringGrowth
