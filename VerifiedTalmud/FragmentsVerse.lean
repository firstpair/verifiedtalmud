import VerifiedTalmud.Catalog

namespace Talmud.FragmentsVerse
open Catalog
set_option autoImplicit false

def source (p : Person) (h r j : Prop) := p=«rabbi-meir» ∧ ((h ∧ ¬r) ∨ j)

theorem fallback (h r j : Prop) : (source «rabbi-meir» h r j ∧ ¬ source «rabbi-meir» h r False) ↔ j ∧ (¬h ∨ r) := by
  unfold source at *
  grind

theorem allocation (h j : Prop) : (source «rabbi-meir» h False j ∧ ¬ source «rabbi-meir» h True j) ↔ h ∧ ¬j := by
  unfold source at *
  grind

end Talmud.FragmentsVerse
