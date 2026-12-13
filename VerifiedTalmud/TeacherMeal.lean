import VerifiedTalmud.Catalog

namespace Talmud.TeacherMeal
open Catalog
set_option autoImplicit false

def reply (p : Person) (s d : Prop) := p=«rav» ∧ (s → ¬d)

theorem conflict (s d : Prop) : (¬ reply «rav» s d) ↔ s ∧ d := by
  unfold reply at *
  grind

theorem inconclusive (d : Prop) : (reply «rav» False d ∧ reply «rav» False (¬d)) ∧ ¬(reply «rav» True d ∧ reply «rav» True (¬d)) := by
  unfold reply at *
  grind

end Talmud.TeacherMeal
