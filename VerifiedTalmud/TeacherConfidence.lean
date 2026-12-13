import VerifiedTalmud.Catalog

namespace Talmud.TeacherConfidence
open Catalog
set_option autoImplicit false

def confidence (p : Person) (k t : Prop) := p=«rav-ashi» ∧ ((k → t) ∧ (¬k → ¬t))

theorem identify (k t : Prop) (h : confidence «rav-ashi» k t) : (t → k) ∧ (¬t → ¬k) := by
  unfold confidence at *
  grind

theorem contrast (k a b : Prop) (h : confidence «rav-ashi» k a) (m : confidence «rav-ashi» (¬k) b) : (a ↔ ¬b) ∧ ¬(a ∧ b) := by
  unfold confidence at *
  grind

end Talmud.TeacherConfidence
