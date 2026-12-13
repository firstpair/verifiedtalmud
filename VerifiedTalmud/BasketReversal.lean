import VerifiedTalmud.Catalog

namespace Talmud.BasketReversal
open Catalog
set_option autoImplicit false

def basket (p : Person) (s m v : Prop) := p=«rava» ∧ (v ↔ m ∧ ¬s) ∨ p=«abaye» ∧ (v ↔ m ∧ s)

theorem dispute (s m : Prop) : (basket «rava» s m True ∧ basket «abaye» s m False) ↔ m ∧ ¬s := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold basket at *
  grind

theorem invariance (m a b : Prop) (x : basket «rava» False m a) (y : basket «abaye» False m b) : basket «rava» True m b ∧ basket «abaye» True m a ∧ ((a ↔ b) ↔ ¬m) := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold basket at *
  grind

end Talmud.BasketReversal
