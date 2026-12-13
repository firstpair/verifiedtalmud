import VerifiedTalmud.Catalog

namespace Talmud.HarvestAgency
open Catalog
set_option autoImplicit false

def sending (p : Person) (i a r : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → r) ∧ (r → ¬a))

theorem initial (i a r : Prop) (x : sending «rabbi-yochanan-b-napacha» i a r) (y : a) : ¬i ∧ ¬r := by
  unfold sending at *
  grind

theorem sale (i r : Prop) : (sending «rabbi-yochanan-b-napacha» i True r ∨ sending «rabbi-yochanan-b-napacha» i False r) ↔ (i → r) := by
  unfold sending at *
  grind

end Talmud.HarvestAgency
