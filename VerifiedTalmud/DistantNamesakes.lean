import VerifiedTalmud.Catalog

namespace Talmud.DistantNamesakes
open Catalog
set_option autoImplicit false

def concern (p : Person) (w t i : Prop) := p=«abaye» ∧ ¬w ∨ p=«rava» ∧ (¬w ∨ t ∨ i)

theorem different (w t i : Prop) : concern «rava» w t i ∧ ¬concern «abaye» w t i ↔ w ∧ (t ∨ i) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold concern at *
  grind

theorem independent (w t i : Prop) (x : w) (a : ¬t) : (concern «rava» w t i ↔ i) ∧ ¬concern «abaye» w t i := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold concern at *
  grind

end Talmud.DistantNamesakes
