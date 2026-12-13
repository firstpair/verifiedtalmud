import VerifiedTalmud.Catalog

namespace Talmud.SackSeparation
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 2:1:12.
MODELING: Five sacks as the model for separation by a blanket. Count forbidden ordered source-target pairs once, distinct source and target. -/

def inventory (sacks : Nat) (others : Nat) (pairs : Nat) := sacks=5 ∧ others+1=sacks ∧ pairs=5*others

theorem crossTransfers (sacks : Nat) (others : Nat) (pairs : Nat) : inventory sacks others pairs → others=4 ∧ pairs=20 := by
  unfold inventory at *
  grind

theorem differentCounts (sacks : Nat) (others : Nat) (pairs : Nat) : inventory sacks others pairs → pairs+sacks=25 := by
  unfold inventory at *
  grind

end Talmud.SackSeparation
