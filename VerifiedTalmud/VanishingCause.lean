import VerifiedTalmud.Catalog

namespace Talmud.VanishingCause
open Catalog
set_option autoImplicit false

def cause (p : Person) (w s a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (s ∧ (a ↔ ¬w))

theorem difference (w s a : Prop) (x : cause «rabbi-yochanan-b-napacha» w s a) : (¬(s ↔ a) ↔ w) ∧ (a → s) := by
  unfold cause at *
  grind

theorem uncertainty (s a : Prop) : (cause «rabbi-yochanan-b-napacha» True s a ∨ cause «rabbi-yochanan-b-napacha» False s a) ↔ s := by
  unfold cause at *
  grind

end Talmud.VanishingCause
