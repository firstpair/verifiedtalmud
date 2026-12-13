import VerifiedTalmud.Catalog

namespace Talmud.WellEnclosure
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 2:1:8.
MODELING: Test one or two occupied houses opening through the courtyard. Compare the proposed force of an eruv with Huna’s refusal to count two as one for these planks. -/

def proposal (houses : Nat) (joined : Prop) := houses=1 ∨ (houses=2 ∧ joined)

def limitRule (p : Person) (houses : Nat) := p=«rav-huna» ∧ houses=1

theorem exception (houses : Nat) (joined : Prop) : proposal houses joined ∧ ¬limitRule «rav-huna» houses ↔ houses=2 ∧ joined := by
  unfold proposal limitRule at *
  grind

theorem recoveringLackOfJoinder (houses : Nat) (joined : Prop) : houses=2 → (¬proposal houses joined ∧ ¬limitRule «rav-huna» houses ↔ ¬joined) := by
  unfold proposal limitRule at *
  grind

end Talmud.WellEnclosure
