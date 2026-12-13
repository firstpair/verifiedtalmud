import VerifiedTalmud.Catalog

namespace Talmud.DavidIntent
open Catalog
set_option autoImplicit false

def reading (p : Person) (subject : Person) (i a : Prop) := p=«rav» ∧ subject=«king-david» ∧ i ∧ ¬a

theorem implication (i a : Prop) (x : reading «rav» «king-david» i a) : ¬(i → a) ∧ ¬(¬a → ¬i) := by
  unfold reading at *
  grind

theorem contrast (i a : Prop) (x : reading «rav» «king-david» i a) (c : Prop) : (c ↔ i ∨ a) → (¬(c ↔ a) ∧ c) := by
  unfold reading at *
  grind

end Talmud.DavidIntent
