import VerifiedTalmud.Catalog

namespace Talmud.CompletionBreak
open Catalog
set_option autoImplicit false

def returning (p : Person) (w e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬w ∨ e)

theorem interruption (e : Prop) : (returning «rabbi-yochanan-b-napacha» False e ∧ ¬ returning «rabbi-yochanan-b-napacha» True e) ↔ ¬e := by
  unfold returning at *
  grind

theorem analogy (w e a : Prop) : ((returning «rabbi-yochanan-b-napacha» w e ∨ a) ∧ ¬ returning «rabbi-yochanan-b-napacha» w e) ↔ a ∧ w ∧ ¬e := by
  unfold returning at *
  grind

end Talmud.CompletionBreak
