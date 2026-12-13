import VerifiedTalmud.Catalog

namespace Talmud.SiseraDurations
open Catalog

/- SOURCE: Rosh Hashanah 33b:9–10.
MODELING: Abaye appeals to the weeping of Sisera’s mother. Compare three equal units under the two readings, leaving durations parametric. -/

def fits (p : Person) (whimper : Nat) (duration : Nat) := p=«siseras-mother» ∧ duration=3*whimper

theorem jointFit (whimper : Nat) (moan : Nat) (duration : Nat) : fits «siseras-mother» whimper duration → (fits «siseras-mother» moan duration ↔ moan=whimper) := by
  unfold fits at *
  grind

theorem gapSize (whimper : Nat) (moan : Nat) (duration : Nat) : fits «siseras-mother» whimper duration → whimper<moan → duration+3≤3*moan := by
  unfold fits at *
  grind

end Talmud.SiseraDurations
