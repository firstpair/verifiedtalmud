import VerifiedTalmud.Catalog

namespace Talmud.AmbiguousVow
open Catalog
set_option autoImplicit false

def accepts (p : Person) (i a : Prop) := i ∧ (¬a ∨ p=«abaye»)

theorem dispute (i a : Prop) : ¬(accepts «abaye» i a ↔ accepts «rava» i a) ↔ i ∧ a := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold accepts at *
  grind

theorem pressure (i a : Prop) (h : accepts «rava» i a) : accepts «abaye» i a ∧ ¬a := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold accepts at *
  grind

end Talmud.AmbiguousVow
