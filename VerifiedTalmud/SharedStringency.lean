import VerifiedTalmud.Catalog

namespace Talmud.SharedStringency
open Catalog
set_option autoImplicit false

def objection (p : Person) (a b c d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((a ∧ c) ∨ (b ∧ d))

theorem gap (a b c d : Prop) (x : a ∨ b) (y : c ∨ d) : ¬objection «rabbi-yehudah-b-ilai» a b c d ↔ (a ∧ ¬b ∧ ¬c ∧ d) ∨ (¬a ∧ b ∧ c ∧ ¬d) := by
  unfold objection at *
  grind

theorem missing (a b : Prop) : objection «rabbi-yehudah-b-ilai» a b True False ∧ objection «rabbi-yehudah-b-ilai» a b False True ↔ a ∧ b := by
  unfold objection at *
  grind

end Talmud.SharedStringency
