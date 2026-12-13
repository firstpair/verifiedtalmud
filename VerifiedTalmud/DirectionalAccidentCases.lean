import VerifiedTalmud.Catalog

namespace Talmud.DirectionalAccidentCases
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 2:1:1.
MODELING: In the accidental cases distinguished by the Mishnah, test whether a fall alone determines the legal category. Direction denotes the underlying action, not the path of a falling object. -/

def classification (descending : Prop) (fall : Prop) (qualifies : Prop) := fall ∧ (qualifies ↔ descending)

def shortcut (fall : Prop) (qualifies : Prop) := qualifies ↔ fall

theorem directionControls (descending : Prop) (fall : Prop) (qualifies : Prop) : classification descending fall qualifies → (¬shortcut fall qualifies ↔ ¬descending) := by
  unfold classification shortcut at *
  grind

theorem twoReports (descending : Prop) (fall : Prop) (qualifies : Prop) : classification descending fall qualifies → ∀ d q, classification d fall q → (¬(qualifies ↔ q) ↔ ¬(descending ↔ d)) := by
  unfold classification at *
  grind

end Talmud.DirectionalAccidentCases
