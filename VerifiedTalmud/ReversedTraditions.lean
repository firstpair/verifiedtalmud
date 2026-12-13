import VerifiedTalmud.Catalog

namespace Talmud.ReversedTraditions
open Catalog
set_option autoImplicit false

def assign (m y n z : Prop) := (m ∧ ¬y ∧ ¬n ∧ z)

theorem reversal (m y n z : Prop) (x : assign m y n z) : (m ↔ ¬n) ∧ (y ↔ ¬z) ∧ ¬(m ↔ y) := by
  unfold assign at *
  grind

theorem selection (m y n z : Prop) (x : assign m y n z) : (m ∧ z) ∧ ¬(m ∧ n) ∧ ¬(y ∧ z) ∧ ¬(y ∨ n) := by
  unfold assign at *
  grind

end Talmud.ReversedTraditions
