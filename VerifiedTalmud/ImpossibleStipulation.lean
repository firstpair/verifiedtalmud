import VerifiedTalmud.Catalog

namespace Talmud.ImpossibleStipulation
open Catalog
set_option autoImplicit false

def possible (p : Person) (f l : Prop) := p=«abaye» ∧ f ∧ l ∨ p=«rava» ∧ f

theorem separate (f l : Prop) : possible «rava» f l ∧ ¬possible «abaye» f l ↔ f ∧ ¬l := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold possible at *
  grind

theorem common (f l : Prop) : (possible «abaye» f l ↔ possible «rava» f l) ↔ (f → l) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold possible at *
  grind

end Talmud.ImpossibleStipulation
