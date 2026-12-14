import VerifiedTalmud.Catalog

namespace Talmud.LibationGrounds
open Catalog
set_option autoImplicit false

def objection (p : Person) (i a : Prop) := p=«rabbi-yehudah-b-bava» ∧ (¬i ∨ ¬a)

theorem conditional (i a : Prop) (x : objection «rabbi-yehudah-b-bava» i a) (y : i) : ¬a ∧ objection «rabbi-yehudah-b-bava» True a := by
  unfold objection at *
  grind

theorem independence : objection «rabbi-yehudah-b-bava» False True ∧ objection «rabbi-yehudah-b-bava» True False ∧ ¬objection «rabbi-yehudah-b-bava» True True := by
  unfold objection at *
  grind

end Talmud.LibationGrounds
