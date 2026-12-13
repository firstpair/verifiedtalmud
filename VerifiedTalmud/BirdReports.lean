import VerifiedTalmud.Catalog

namespace Talmud.BirdReports
open Catalog
set_option autoImplicit false

def reports (p : Person) (d s c : Prop) := p=«rav» ∧ ((d ∧ ¬s ∧ ¬c) ∨ (¬d ∧ c))

theorem conflict (d s c : Prop) (x : reports «rav» d s c) : (d ↔ ¬c) ∧ (d → ¬s) := by
  unfold reports at *
  grind

theorem openCase (d c : Prop) : (reports «rav» d True c ∧ reports «rav» d False c) ↔ ¬d ∧ c := by
  unfold reports at *
  grind

end Talmud.BirdReports
