import VerifiedTalmud.Catalog

namespace Talmud.EggPreparationTiming
open Catalog

/- SOURCE: Beitzah 4a:15–17.
MODELING: Use Rabbi Yohanan's next-day allowance as explained to the host. Distinguish preparation today from use tomorrow. Compare the proposed plan with waiting, without choosing between the schools. -/

def allowance (p : Person) (nextDay : Prop) (prepareToday : Prop) (useTomorrow : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (nextDay → useTomorrow) ∧ ¬prepareToday

def plan (prepareToday : Prop) (useTomorrow : Prop) := prepareToday ∧ useTomorrow

theorem hostPlanRejected (nextDay : Prop) (prepareToday : Prop) (useTomorrow : Prop) : allowance «rabbi-yochanan-b-napacha» nextDay prepareToday useTomorrow → nextDay → useTomorrow ∧ ¬plan prepareToday useTomorrow := by
  unfold allowance plan at *
  grind

theorem twoActionsSeparated (nextDay : Prop) (prepareToday : Prop) (useTomorrow : Prop) : nextDay → (allowance «rabbi-yochanan-b-napacha» nextDay prepareToday useTomorrow ↔ useTomorrow ∧ ¬(prepareToday ↔ useTomorrow)) := by
  unfold allowance at *
  grind

end Talmud.EggPreparationTiming
