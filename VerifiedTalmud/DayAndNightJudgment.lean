import VerifiedTalmud.Catalog

namespace Talmud.DayAndNightJudgment
open Catalog

/- SOURCE: Sanhedrin 34b:8–9.
MODELING: Use Rava's reconciliation for monetary cases. Compare the day restriction applied to both stages with the requirement that commencement alone be in daylight. Assume a chronologically possible hearing. -/

def both (startsDay : Prop) (endsDay : Prop) := startsDay ∧ endsDay

def qualified (p : Person) (startsDay : Prop) := p=rava ∧ startsDay

theorem recoveredCases (startsDay : Prop) (endsDay : Prop) : qualified rava startsDay ∧ ¬both startsDay endsDay ↔ startsDay ∧ ¬endsDay := by
  unfold both qualified at *
  grind

theorem swappingStages (startsDay : Prop) (endsDay : Prop) : qualified rava startsDay ∧ qualified rava endsDay ↔ both startsDay endsDay := by
  unfold both qualified at *
  grind

end Talmud.DayAndNightJudgment
