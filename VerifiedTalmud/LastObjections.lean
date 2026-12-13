import VerifiedTalmud.Catalog

namespace Talmud.LastObjections
open Catalog
set_option autoImplicit false

def acquisition (p : Person) (c f v : Prop) := p=«rav» ∧ ((c ∧ f → v) ∧ ¬v)

theorem highPriest (c f v : Prop) (x : acquisition «rav» c f v) (y : f) : ¬c := by
  unfold acquisition at *
  grind

theorem persistence (c f : Prop) (x : c) : acquisition «rav» c f False ↔ ¬f := by
  unfold acquisition at *
  grind

end Talmud.LastObjections
