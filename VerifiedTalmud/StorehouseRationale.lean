import VerifiedTalmud.Catalog

namespace Talmud.StorehouseRationale
open Catalog
set_option autoImplicit false

def assign (p : Person) (b s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b ↔ ¬s)

theorem recover (b s : Prop) (a : assign «rabbi-yochanan-b-napacha» b s) (h : b) : ¬s ∧ ¬assign «rabbi-yochanan-b-napacha» s False := by
  unfold assign at *
  grind

theorem symmetry (b s : Prop) (a : assign «rabbi-yochanan-b-napacha» b s) : assign «rabbi-yochanan-b-napacha» s b ∧ ¬assign «rabbi-yochanan-b-napacha» b b := by
  unfold assign at *
  grind

end Talmud.StorehouseRationale
