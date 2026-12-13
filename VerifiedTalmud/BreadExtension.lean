import VerifiedTalmud.Catalog

namespace Talmud.BreadExtension
open Catalog
set_option autoImplicit false

def loaves (p : Person) (q b e : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (q ∨ b ∧ e)

theorem split (q b : Prop) : (loaves «rabbi-yehoshua-b-hananyah» q b True ∧ ¬ loaves «rabbi-yehoshua-b-hananyah» q b False) ↔ b ∧ ¬q := by
  unfold loaves at *
  grind

theorem retention (q b : Prop) : ((q ∨ b) → loaves «rabbi-yehoshua-b-hananyah» q b False) ↔ (b → q) := by
  unfold loaves at *
  grind

end Talmud.BreadExtension
