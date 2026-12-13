import VerifiedTalmud.Catalog

namespace Talmud.PairedAgency
open Catalog
set_option autoImplicit false

def objection (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬(a ∧ b)

theorem one (a b : Prop) (x : a ∨ b) (h : objection «rabbi-yochanan-b-napacha» a b) : a ↔ ¬b := by
  unfold objection at *
  grind

theorem join (a b : Prop) : objection «rabbi-yochanan-b-napacha» a b ∧ ¬objection «rabbi-yochanan-b-napacha» a True ↔ a ∧ ¬b := by
  unfold objection at *
  grind

end Talmud.PairedAgency
