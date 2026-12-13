import VerifiedTalmud.Catalog

namespace Talmud.ReleaseIntent
open Catalog
set_option autoImplicit false

def intent (p : Person) (a b v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (v → a ∧ b)

theorem unilateral (a b : Prop) (x : ¬(a ↔ b)) : ¬intent «rabbi-yochanan-b-napacha» a b True ∧ intent «rabbi-yochanan-b-napacha» a b False := by
  unfold intent at *
  grind

theorem payment (a b : Prop) : (intent «rabbi-yochanan-b-napacha» a b True ∧ intent «rabbi-yochanan-b-napacha» a b False) ↔ a ∧ b := by
  unfold intent at *
  grind

end Talmud.ReleaseIntent
