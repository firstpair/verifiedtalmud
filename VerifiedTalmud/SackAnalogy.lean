import VerifiedTalmud.Catalog

namespace Talmud.SackAnalogy
open Catalog
set_option autoImplicit false

def challenge (p : Person) (f t : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (f ∧ t)

theorem first (f t : Prop) : (challenge «rabbi-yehoshua-b-levi» f t ∧ ¬challenge «rabbi-yehoshua-b-levi» False t) ↔ f ∧ t := by
  unfold challenge at *
  grind

theorem placement (f t : Prop) : (challenge «rabbi-yehoshua-b-levi» f t ∨ challenge «rabbi-yehoshua-b-levi» (¬f) t) ↔ t := by
  unfold challenge at *
  grind

end Talmud.SackAnalogy
