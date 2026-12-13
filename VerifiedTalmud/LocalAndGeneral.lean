import VerifiedTalmud.Catalog

namespace Talmud.LocalAndGeneral
open Catalog
set_option autoImplicit false

def support (p : Person) (l g e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∨ g ∧ ¬e)

theorem specific (g e : Prop) : (support «rabbi-yochanan-b-napacha» True g e ∧ ¬ support «rabbi-yochanan-b-napacha» False g e) ↔ ¬g ∨ e := by
  unfold support at *
  grind

theorem indeterminate (l e : Prop) : (support «rabbi-yochanan-b-napacha» l True e ∧ support «rabbi-yochanan-b-napacha» l False e) ↔ l := by
  unfold support at *
  grind

end Talmud.LocalAndGeneral
