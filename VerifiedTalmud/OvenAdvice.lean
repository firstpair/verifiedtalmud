import VerifiedTalmud.Catalog

namespace Talmud.OvenAdvice
open Catalog
set_option autoImplicit false

def sequence (p : Person) (e f r : Prop) := p=«rabbi-chiyya» ∧ ((e ↔ f) ∧ (r ↔ ¬f))

theorem fallback (e f r : Prop) (x : sequence «rabbi-chiyya» e f r) : (e ↔ ¬r) ∧ (e ∨ r) := by
  unfold sequence at *
  grind

theorem change (e f r g s : Prop) (x : sequence «rabbi-chiyya» e f r) (y : sequence «rabbi-chiyya» e g s) : (f ↔ g) ∧ (r ↔ s) := by
  unfold sequence at *
  grind

end Talmud.OvenAdvice
