import VerifiedTalmud.Catalog

namespace Talmud.LadderAndSupport
open Catalog

/- SOURCE: Shabbat 155a:3–4.
MODELING: Direct denotes the ladder resting against the tree and step denotes direct foot use of a supporting peg. Test Ashi's two restrictions together. -/

def clearance (p : Person) (direct : Prop) (step : Prop) := p=«rav-ashi» ∧ ¬direct ∧ ¬step

theorem movingOnlyTheLadder (step : Prop) : ¬clearance «rav-ashi» True step ∧ clearance «rav-ashi» False step ↔ ¬step := by
  unfold clearance at *
  grind

theorem remainingObjection (direct : Prop) (step : Prop) : ¬(direct ↔ step) → ¬clearance «rav-ashi» direct step := by
  unfold clearance at *
  grind

end Talmud.LadderAndSupport
