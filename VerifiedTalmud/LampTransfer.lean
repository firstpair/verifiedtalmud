import VerifiedTalmud.Catalog

namespace Talmud.LampTransfer
open Catalog
set_option autoImplicit false

def objection (p : Person) (w d : Prop) := p=«rav» ∧ (w ∨ ¬d)

theorem direct (d : Prop) : (objection «rav» True d ∧ ¬objection «rav» False d) ↔ d := by
  unfold objection at *
  grind

theorem evidence (w : Prop) : objection «rav» w False ∧ (objection «rav» w True ↔ w) := by
  unfold objection at *
  grind

end Talmud.LampTransfer
