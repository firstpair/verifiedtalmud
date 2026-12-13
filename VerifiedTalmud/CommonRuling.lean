import VerifiedTalmud.Catalog

namespace Talmud.CommonRuling
open Catalog

/- SOURCE: Shabbat 34a:2.
MODELING: Shimon addresses the elder’s protest. Ignore the later encounter with Judah. Read the first counterfactual as absence in line with its continuation. -/

def defense (p : Person) (present : Prop) (counted : Prop) := p=«shimon-bar-yochai» ∧ (¬present ∨ (present ∧ ¬counted))

theorem jointParticipation (present : Prop) (counted : Prop) : ¬defense «shimon-bar-yochai» present counted ↔ present ∧ counted := by
  unfold defense at *
  grind

theorem countImpliesAttendance (present : Prop) (counted : Prop) : (counted → present) → (defense «shimon-bar-yochai» present counted ↔ ¬counted) := by
  unfold defense at *
  grind

end Talmud.CommonRuling
