import VerifiedTalmud.Catalog

namespace Talmud.ArchWages
open Catalog
set_option autoImplicit false

def wages (p : Person) (u b w : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((b → u) ∧ (¬b → w))

theorem before (u b w : Prop) (x : wages «rabbi-yochanan-b-napacha» u b w) : (¬u → ¬b ∧ w) ∧ (¬w → u) := by
  unfold wages at *
  grind

theorem later (w : Prop) : wages «rabbi-yochanan-b-napacha» True True w ∧ (wages «rabbi-yochanan-b-napacha» False False w ↔ w) := by
  unfold wages at *
  grind

end Talmud.ArchWages
