import VerifiedTalmud.Catalog

namespace Talmud.LifelongStudy
open Catalog
set_option autoImplicit false

def continues (p : Person) (t w a : Prop) := p=«rabbi-nehorai» ∧ (t ∨ (w ∧ a))

theorem age (w a : Prop) : (continues «rabbi-nehorai» True w a ∧ ¬ continues «rabbi-nehorai» False w a) ↔ ¬w ∨ ¬a := by
  unfold continues at *
  grind

theorem stages (w a : Prop) (h : continues «rabbi-nehorai» False w a) : continues «rabbi-nehorai» True w (¬a) ∧ ¬ continues «rabbi-nehorai» False w (¬a) := by
  unfold continues at *
  grind

end Talmud.LifelongStudy
