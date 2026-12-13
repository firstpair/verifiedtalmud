import VerifiedTalmud.Catalog

namespace Talmud.ReplacementPair
open Catalog
set_option autoImplicit false

def unused (p : Person) (f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ f ∨ p=«rav» ∧ ¬f

theorem opposite (f : Prop) : (unused «rabbi-yochanan-b-napacha» f ↔ ¬unused «rav» f) ∧ (unused «rav» f ↔ unused «rabbi-yochanan-b-napacha» (¬f)) := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold unused at *
  grind

theorem which (p : Person) (f : Prop) (h : unused p f) : (f ↔ p=«rabbi-yochanan-b-napacha») ∧ (¬f ↔ p=«rav») := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold unused at *
  grind

end Talmud.ReplacementPair
