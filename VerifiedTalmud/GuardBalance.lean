import VerifiedTalmud.Catalog

namespace Talmud.GuardBalance
open Catalog
set_option autoImplicit false

def closer (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ a ∧ ¬b

theorem tie (a b : Prop) : ¬closer «rabbi-yochanan-b-napacha» a b ∧ ¬closer «rabbi-yochanan-b-napacha» b a ↔ (a ↔ b) := by
  unfold closer at *
  grind

theorem exclusive (a b : Prop) (x : closer «rabbi-yochanan-b-napacha» a b) : ¬closer «rabbi-yochanan-b-napacha» b a ∧ closer «rabbi-yochanan-b-napacha» (¬b) (¬a) := by
  unfold closer at *
  grind

end Talmud.GuardBalance
