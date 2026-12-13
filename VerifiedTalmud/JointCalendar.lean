import VerifiedTalmud.Catalog

namespace Talmud.JointCalendar
open Catalog
set_option autoImplicit false

def schedule (p : Person) (s o : Prop) := p=«rav-chisda» ∧ (s ∧ o)

theorem revision (s o : Prop) : (s ∧ ¬schedule «rav-chisda» s o) ↔ s ∧ ¬o := by
  unfold schedule at *
  grind

theorem joint (s o : Prop) (x : s ∨ o) : ¬schedule «rav-chisda» s o ↔ ¬(s ↔ o) := by
  unfold schedule at *
  grind

end Talmud.JointCalendar
