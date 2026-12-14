import VerifiedTalmud.Catalog

namespace Talmud.WineskinPremise
open Catalog
set_option autoImplicit false

def objection (p : Person) (b r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬b ∨ r)

theorem ownGround (b : Prop) (h : ¬b) : objection «rabbi-yehudah-b-ilai» b True ∧ objection «rabbi-yehudah-b-ilai» b False := by
  unfold objection at *
  grind

theorem conditional (b r : Prop) : (objection «rabbi-yehudah-b-ilai» b r ∧ ¬objection «rabbi-yehudah-b-ilai» b False) ↔ b ∧ r := by
  unfold objection at *
  grind

end Talmud.WineskinPremise
