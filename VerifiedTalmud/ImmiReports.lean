import VerifiedTalmud.Catalog

namespace Talmud.ImmiReports
open Catalog
set_option autoImplicit false

def reports (p : Person) (g j t : Prop) := p=«rebbi-jacob-b-immi» ∧ (¬g ∧ j ∧ (t → (g ↔ j)))

theorem conflict (g j t : Prop) (x : reports «rebbi-jacob-b-immi» g j t) : ¬t ∧ ¬(j → g) := by
  unfold reports at *
  grind

theorem converse (t : Prop) : ¬reports «rebbi-jacob-b-immi» True False t ∧ reports «rebbi-jacob-b-immi» False True False := by
  unfold reports at *
  grind

end Talmud.ImmiReports
