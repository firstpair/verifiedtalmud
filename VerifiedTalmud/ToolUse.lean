import VerifiedTalmud.Catalog

namespace Talmud.ToolUse
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:2:1–3.
MODELING: Read the need restriction as the proposed Nehemiah interpretation. Compare Rav’s agreement report only for the listed dedicated implements. -/

def conflict (p : Person) (dedicated need : Prop) := p=rav ∧ ¬dedicated ∧ ¬need
def excluded (p : Person) (need : Prop) := p=«rabbi-nehemiyah» ∧ ¬need

theorem whereCase (d n : Prop) (h : excluded «rabbi-nehemiyah» n) : conflict rav d n ↔ ¬d := by
  unfold conflict excluded at *
  grind

theorem ordinary (n : Prop) : ¬conflict rav False n ∧ ¬excluded «rabbi-nehemiyah» n ↔ n := by
  unfold conflict excluded at *
  grind

end Talmud.ToolUse
