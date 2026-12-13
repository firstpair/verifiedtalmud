import VerifiedTalmud.Catalog

namespace Talmud.ConvertsMotive
open Catalog
set_option autoImplicit false

def objection (p : Person) (i r a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → ¬a) ∧ (r → a))

theorem clash (i r a : Prop) (h : objection «rabbi-yochanan-b-napacha» i r a) : ¬(i ∧ r) ∧ (i → ¬r) := by
  unfold objection at *
  grind

theorem repair (i r : Prop) (h : i ∧ r) : ¬objection «rabbi-yochanan-b-napacha» i r True ∧ objection «rabbi-yochanan-b-napacha» (i ∧ ¬r) r True := by
  unfold objection at *
  grind

end Talmud.ConvertsMotive
