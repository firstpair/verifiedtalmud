import VerifiedTalmud.Catalog

namespace Talmud.AnalogyDomain
open Catalog
set_option autoImplicit false

def tests (p : Person) (m s : Prop) := p=«rabbi-meir» ∧ s ∨ p=«shimon-bar-yochai» ∧ ¬m ∧ s

theorem contrast (m s : Prop) : (tests «rabbi-meir» m s ∧ ¬tests «shimon-bar-yochai» m s) ↔ m ∧ s := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold tests at *
  grind

theorem necessity (m s : Prop) : (tests «rabbi-meir» m s ↔ tests «shimon-bar-yochai» m s) ↔ (m → ¬s) := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold tests at *
  grind

end Talmud.AnalogyDomain
