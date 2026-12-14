import VerifiedTalmud.Catalog

namespace Talmud.TravelerPiety
open Catalog

/- SOURCE: Chullin 130b:11–12.
MODELING: Read the inference on wealth as an expectation restricted to the wealthy traveler and Hisda’s reply as distinguishing piety from court enforcement. -/

def inference (poor : Prop) (expected : Prop) := expected ↔ ¬poor

def answer (p : Person) (enforceable : Prop) := p=«rav-chisda» ∧ ¬enforceable

theorem differenceOfLevels (poor : Prop) (expected : Prop) (enforceable : Prop) : inference poor expected → answer «rav-chisda» enforceable → (¬(expected ↔ enforceable) ↔ ¬poor) := by
  unfold inference answer at *
  grind

theorem whoWouldEscapeContradiction (poor : Prop) (expected : Prop) (enforceable : Prop) : inference poor expected → answer «rav-chisda» enforceable → (expected → enforceable) → poor := by
  unfold inference answer at *
  grind

end Talmud.TravelerPiety
