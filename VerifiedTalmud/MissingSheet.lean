import VerifiedTalmud.Catalog

namespace Talmud.MissingSheet
open Catalog
set_option autoImplicit false

def objection (p : Person) (m o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ m ∨ p=«rav-yosef-b-chiyya» ∧ o

theorem separate (m o : Prop) : (objection «rav-yosef-b-chiyya» m o ∧ ¬objection «rabbi-yochanan-b-napacha» m o) ↔ o ∧ ¬m := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold objection at *
  grind

theorem restore (m o : Prop) (x : objection «rabbi-yochanan-b-napacha» m o) (y : objection «rav-yosef-b-chiyya» m o) : ¬objection «rabbi-yochanan-b-napacha» False o ∧ objection «rav-yosef-b-chiyya» False o ∧ m := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-yosef-b-chiyya» := by decide
  unfold objection at *
  grind

end Talmud.MissingSheet
