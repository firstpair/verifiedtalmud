import VerifiedTalmud.Catalog

namespace Talmud.DualStatusBarriers
open Catalog

/- SOURCE: Yoma 12b:12–13.
MODELING: Model Yose's two independent reasons after the first priest's return. Only these barriers are tested. Removing a barrier need not suffice for office. -/

def limits (p : Person) (rivalry : Prop) (demotion : Prop) (high : Prop) (ordinary : Prop) := p=«rabbi-yose-b-chalafta» ∧ (rivalry → ¬high) ∧ (demotion → ¬ordinary)

theorem aRoleNeedsAnException (rivalry : Prop) (demotion : Prop) (high : Prop) (ordinary : Prop) : limits «rabbi-yose-b-chalafta» rivalry demotion high ordinary → high ∨ ordinary → ¬rivalry ∨ ¬demotion := by
  unfold limits at *
  grind

theorem differentConsequences (rivalry : Prop) (demotion : Prop) : rivalry → ¬demotion → limits «rabbi-yose-b-chalafta» rivalry demotion False True ∧ ¬limits «rabbi-yose-b-chalafta» rivalry demotion True False := by
  unfold limits at *
  grind

end Talmud.DualStatusBarriers
