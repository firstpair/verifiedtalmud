import VerifiedTalmud.Catalog

namespace Talmud.DoubleError
open Catalog
set_option autoImplicit false

def double (p : Person) (e w k : Prop) := (p=«abaye» ∨ p=«rava») ∧ e ∧ w ∧ (k → ¬w)

theorem constraint (e w k : Prop) (h : double «abaye» e w k) : double «rava» e w k ∧ ¬k := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold double at *
  grind

theorem failure (e w : Prop) (x : e) : ¬double «rava» e w True ∧ (double «abaye» e w False ↔ w) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold double at *
  grind

end Talmud.DoubleError
