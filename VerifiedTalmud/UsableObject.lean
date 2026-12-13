import VerifiedTalmud.Catalog

namespace Talmud.UsableObject
open Catalog
set_option autoImplicit false

def utensil (p : Person) (f u : Prop) := p=«abaye» ∧ u ∨ p=«rava» ∧ f

theorem distinguish (f u : Prop) (h : f → u) : ¬(utensil «abaye» f u ↔ utensil «rava» f u) ↔ u ∧ ¬f := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold utensil at *
  grind

theorem implication (f u : Prop) (h : f → u) (x : utensil «rava» f u) : utensil «abaye» f u ∧ ¬utensil «rava» (¬f) u := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold utensil at *
  grind

end Talmud.UsableObject
