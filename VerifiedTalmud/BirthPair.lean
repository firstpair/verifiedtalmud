import VerifiedTalmud.Catalog

namespace Talmud.BirthPair
open Catalog
set_option autoImplicit false

def pair (p : Person) (s z b : Prop) := p=«shimon-bar-yochai» ∧ ((s → ¬z ∧ ¬b) ∧ (¬s → z ∧ b))

theorem track (s z b : Prop) (x : pair «shimon-bar-yochai» s z b) : (z ↔ b) ∧ (z ↔ ¬s) := by
  unfold pair at *
  grind

theorem separate (s z : Prop) : ¬pair «shimon-bar-yochai» s z (¬z) ∧ (pair «shimon-bar-yochai» s z z ↔ (z ↔ ¬s)) := by
  unfold pair at *
  by_cases h : s <;> grind

end Talmud.BirthPair
