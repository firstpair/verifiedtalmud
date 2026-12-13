import VerifiedTalmud.Catalog

namespace Talmud.FigureContexts
open Catalog
set_option autoImplicit false

def found (p : Person) (m : Prop) := p=«rava» ∨ p=«abaye» ∧ ¬m

theorem difference (m : Prop) : found «rava» m ∧ ¬found «abaye» m ↔ m := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold found at *
  grind

theorem contrast (m n : Prop) (x : found «abaye» m) (y : ¬found «abaye» n) : n ∧ ¬m ∧ found «rava» n := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold found at *
  grind

end Talmud.FigureContexts
