import VerifiedTalmud.Catalog

namespace Talmud.RemovableSweat
open Catalog

/- SOURCE: Ketubot 75a:8.
MODELING: Yose bar Hanina distinguishes removable from persistent sweat. Consider only disqualification on this ground. -/

def caseRule (p : Person) (removable : Prop) (barred : Prop) := p=«rabbi-yose-b-chanina» ∧ (barred ↔ ¬removable)

theorem sameFinding (removable : Prop) (barred : Prop) (other : Prop) : caseRule «rabbi-yose-b-chanina» removable barred → caseRule «rabbi-yose-b-chanina» other barred → (other ↔ removable) := by
  unfold caseRule at *
  grind

theorem incompatibleReports (removable : Prop) (barred : Prop) : caseRule «rabbi-yose-b-chanina» removable barred → ¬caseRule «rabbi-yose-b-chanina» removable (¬barred) := by
  unfold caseRule at *
  grind

end Talmud.RemovableSweat
