import VerifiedTalmud.Catalog

namespace Talmud.TribesCondition
open Catalog
set_option autoImplicit false

def returning (p : Person) (c r : Prop) := p=«rabbi-akiva» ∧ ¬r ∨ p=«shimon-bar-yochai» ∧ (r ↔ ¬c)

theorem agreement (c r : Prop) (h : returning «rabbi-akiva» c r) : returning «shimon-bar-yochai» c r ↔ c := by
  have distinct : «rabbi-akiva» ≠ «shimon-bar-yochai» := by decide
  unfold returning at *
  grind

theorem changed (c r : Prop) (h : returning «shimon-bar-yochai» c r) : (¬returning «rabbi-akiva» c r ↔ r) ∧ (returning «rabbi-akiva» c (¬r) ↔ ¬c) := by
  have distinct : «rabbi-akiva» ≠ «shimon-bar-yochai» := by decide
  unfold returning at *
  grind

end Talmud.TribesCondition
