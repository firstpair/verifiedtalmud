import VerifiedTalmud.Catalog

namespace Talmud.TerraceRows
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 6:2:1.
MODELING: Use the second clause’s ten-handbreadth threshold for combining two rows. No generation assigned to Eliezer ben Jacob and no identification of the second sage. -/

def combine (height : Nat) := height<10

theorem firstSeparation (height : Nat) : combine height ∧ ¬combine (height+1) ↔ height=9 := by
  unfold combine at *
  grind

theorem remainingRise (height : Nat) (rise : Nat) : combine height → (¬combine (height+rise) ↔ 10-height≤rise) := by
  unfold combine at *
  grind

end Talmud.TerraceRows
