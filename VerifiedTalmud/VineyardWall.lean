import VerifiedTalmud.Catalog

namespace Talmud.VineyardWall
open Catalog

/- SOURCE: Eruvin 92b:6–8.
MODELING: Test Abaye’s objection under the proposed courtyard reading. Assume the direction where enclosure would bar planting. Measure distance in whole cubits. -/

def allowed (p : Person) (wall : Prop) (distance : Nat) := p=abaye ∧ ¬wall ∧ 4≤distance

theorem loss (n : Nat) : allowed abaye False n ∧ ¬allowed abaye True n ↔ n≥4 := by
  unfold allowed at *
  grind

theorem extra (d x : Nat) (h : allowed abaye False d) : allowed abaye False (d+x) ∧ ¬allowed abaye True (d+x) := by
  unfold allowed at *
  grind

end Talmud.VineyardWall
