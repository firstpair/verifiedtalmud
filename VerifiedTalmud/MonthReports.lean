import VerifiedTalmud.Catalog

namespace Talmud.MonthReports
open Catalog
set_option autoImplicit false

def reports (p : Person) (m v : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((m ↔ ¬v))

theorem exclusive (m v : Prop) (h : reports «rabbi-yehoshua-b-levi» m v) : ¬reports «rabbi-yehoshua-b-levi» m (¬v) ∧ reports «rabbi-yehoshua-b-levi» (¬m) (¬v) := by
  unfold reports at *
  grind

theorem inference (m v w : Prop) (x : reports «rabbi-yehoshua-b-levi» m v) (y : reports «rabbi-yehoshua-b-levi» m w) : (v ↔ w) ∧ (v ↔ ¬m) := by
  unfold reports at *
  grind

end Talmud.MonthReports
