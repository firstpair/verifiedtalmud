import VerifiedTalmud.Catalog

namespace Talmud.MurkyWaterBarrier
open Catalog

/- SOURCE: Berakhot 25b:5.
MODELING: Model only the visibility rationale in the two variant transmissions. Treat lack of visibility as necessary, not sufficient. -/

def screen (murky : Prop) (visible : Prop) := murky → ¬visible

def requirement (visible : Prop) (allowed : Prop) := allowed → ¬visible

theorem whenTheConditionBinds (murky : Prop) (visible : Prop) (allowed : Prop) : screen murky visible → ¬requirement visible allowed → ¬murky ∧ visible ∧ allowed := by
  unfold screen requirement at *
  grind

theorem opaqueWaterLeavesRoom (murky : Prop) (visible : Prop) : screen murky visible → murky → requirement visible True ∧ requirement visible False := by
  unfold screen requirement at *
  grind

end Talmud.MurkyWaterBarrier
