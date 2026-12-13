import VerifiedTalmud.Catalog

namespace Talmud.PracticalStudy
open Catalog
set_option autoImplicit false

def study (p : Person) (u r : Prop) := p=«abaye» ∧ (u ∨ r)

theorem alternative (u r : Prop) : study «abaye» u r ∧ ¬u ↔ ¬u ∧ r := by
  unfold study at *
  grind

theorem reply (r : Prop) : study «abaye» True r ∧ study «abaye» False r ↔ r := by
  unfold study at *
  grind

end Talmud.PracticalStudy
