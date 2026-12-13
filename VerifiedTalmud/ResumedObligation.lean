import VerifiedTalmud.Catalog

namespace Talmud.ResumedObligation
open Catalog
set_option autoImplicit false

def returning (p : Person) (s e j : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬s ∨ e ∨ j)

theorem difference (s e : Prop) : (returning «rabbi-yochanan-b-napacha» s e True ∧ ¬ returning «rabbi-yochanan-b-napacha» s e False) ↔ s ∧ ¬e := by
  unfold returning at *
  grind

theorem boundary (e j : Prop) : (returning «rabbi-yochanan-b-napacha» False e j ∧ ¬ returning «rabbi-yochanan-b-napacha» True e j) ↔ ¬e ∧ ¬j := by
  unfold returning at *
  grind

end Talmud.ResumedObligation
