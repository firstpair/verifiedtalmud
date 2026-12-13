import VerifiedTalmud.Catalog

namespace Talmud.DemaiReturnOnWeekdays
open Catalog

/- SOURCE: Chullin 75b:17.
MODELING: Within the reported demai case, compare Shimon Shezuri's extension upon inquiry with a hypothetical restriction to days other than ordinary weekdays. The test is limited to this authorization. -/

def scope (p : Person) (returned : Prop) (assured : Prop) (mayRely : Prop) := p=«rabbi-shimon-shezuri» ∧ (mayRely ↔ returned ∧ assured)

def restricted (returned : Prop) (assured : Prop) (weekday : Prop) (mayRely : Prop) := mayRely ↔ returned ∧ assured ∧ ¬weekday

theorem differenceAttributableToTheDay (returned : Prop) (assured : Prop) (weekday : Prop) (mayRely : Prop) : scope «rabbi-shimon-shezuri» returned assured mayRely → (¬restricted returned assured weekday mayRely ↔ returned ∧ assured ∧ weekday) := by
  unfold scope restricted at *
  grind

theorem weekdayDenial (returned : Prop) (assured : Prop) (weekday : Prop) (mayRely : Prop) : scope «rabbi-shimon-shezuri» returned assured mayRely → weekday → returned → (¬mayRely ↔ ¬assured) := by
  unfold scope at *
  grind

end Talmud.DemaiReturnOnWeekdays
