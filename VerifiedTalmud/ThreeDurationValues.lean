import VerifiedTalmud.Catalog

namespace Talmud.ThreeDurationValues
open Catalog

/- SOURCE: Niddah 38a:18–19.
MODELING: Treat Shmuel's three numbers as textual calendar alternatives, not a medical prediction. Measure distance from their two endpoints. -/

def window (p : Person) (days : Nat) := p=«shmuel-(amora)» ∧ (days=271 ∨ days=272 ∨ days=273)

theorem uniqueMidpoint (days : Nat) : window «shmuel-(amora)» days → (days-271=273-days ↔ days=272) := by
  unfold window at *
  grind

theorem pairSpread (short : Nat) (long : Nat) : window «shmuel-(amora)» short → window «shmuel-(amora)» long → long≤short+2 ∧ (long=short+2 ↔ short=271 ∧ long=273) := by
  unfold window at *
  grind

end Talmud.ThreeDurationValues
