import VerifiedTalmud.Catalog

namespace Talmud.DesignationAndCompliance
open Catalog

/- SOURCE: Kiddushin 57a:10.
MODELING: Compare Rabbi Jacob's designation rationale with Rabbi Shimon's release for noncompliance. Use proper performance as an additional condition for this particular bar, not as a general law. -/

def designatedBar (designated : Prop) := designated

def performedBar (p : Person) (designated : Prop) (proper : Prop) := p=«shimon-bar-yochai» ∧ designated ∧ proper

theorem relevanceOfDesignation (designated : Prop) (proper : Prop) : ¬(designatedBar designated ↔ performedBar «shimon-bar-yochai» designated proper) ↔ designated ∧ ¬proper := by
  unfold designatedBar performedBar at *
  grind

theorem restoringCompliance (designated : Prop) (proper : Prop) : (performedBar «shimon-bar-yochai» designated True ↔ designatedBar designated) ∧ (performedBar «shimon-bar-yochai» designated True ∧ ¬performedBar «shimon-bar-yochai» designated proper ↔ designated ∧ ¬proper) := by
  unfold designatedBar performedBar at *
  grind

end Talmud.DesignationAndCompliance
