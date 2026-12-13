import VerifiedTalmud.Catalog

namespace Talmud.RestoredScript
open Catalog

/- SOURCE: Sanhedrin 22a:3–4.
MODELING: Rabbi’s account of Ashurit separates initial and restored use from an intervening disruption. No claim about an alternate script’s precise identity. -/

def restoration (p : Person) (initial : Prop) (middle : Prop) (finalUse : Prop) := p=rabi ∧ initial ∧ ¬middle ∧ finalUse

theorem interruptedContinuity (initial : Prop) (middle : Prop) (finalUse : Prop) : initial → finalUse → (restoration rabi initial middle finalUse ↔ ¬(initial ∧ middle ∧ finalUse)) := by
  unfold restoration at *
  grind

theorem monotoneCounterexample (initial : Prop) (middle : Prop) (finalUse : Prop) : restoration rabi initial middle finalUse → ¬(initial → middle) ∧ ¬(¬middle → ¬finalUse) := by
  unfold restoration at *
  grind

end Talmud.RestoredScript
