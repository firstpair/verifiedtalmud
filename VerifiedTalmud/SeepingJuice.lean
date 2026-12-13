import VerifiedTalmud.Catalog

namespace Talmud.SeepingJuice
open Catalog
set_option autoImplicit false

def reports (p : Person) (h j q : Prop) := p=«abaye» ∧ (h ∧ (q → j))

theorem novel (h j : Prop) (x : reports «abaye» h j False) (z : ¬j) : h ∧ ¬reports «abaye» h j True := by
  unfold reports at *
  grind

theorem difference (h j : Prop) : (reports «abaye» h j False ∧ ¬reports «abaye» h j True) ↔ h ∧ ¬j := by
  unfold reports at *
  grind

end Talmud.SeepingJuice
