import VerifiedTalmud.Catalog

namespace Talmud.SmallOvenRemnant
open Catalog

/- SOURCE: Chullin 124a:7–9.
MODELING: Compare Meir's four-handbreadth remnant with the Sages' majority rule for a small oven. Use integral handbreadths and actual remnants no larger than the original. -/

def fixed (p : Person) (leftOver : Nat) := p=«rabbi-meir» ∧ 4≤leftOver

def majority (whole : Nat) (leftOver : Nat) := whole<2*leftOver

theorem belowFour (whole : Nat) (leftOver : Nat) : majority whole leftOver → ¬fixed «rabbi-meir» leftOver → whole≤5 := by
  unfold fixed majority at *
  grind

theorem reverseSeparation (whole : Nat) (leftOver : Nat) : fixed «rabbi-meir» leftOver → ¬majority whole leftOver → 8≤whole := by
  unfold fixed majority at *
  grind

end Talmud.SmallOvenRemnant
