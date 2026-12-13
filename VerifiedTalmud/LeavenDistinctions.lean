import VerifiedTalmud.Catalog

namespace Talmud.LeavenDistinctions
open Catalog
set_option autoImplicit false

def prohibition (p : Person) (l k i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ l ∧ ¬k ∧ i ∨ p=«shimon-bar-yochai» ∧ (l → k) ∧ i

theorem dispute (l k i : Prop) (h : prohibition «rabbi-yehudah-b-ilai» l k i) : ¬ prohibition «shimon-bar-yochai» l k i ∧ prohibition «shimon-bar-yochai» (¬l) k i := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold prohibition at *
  grind

theorem residual (l i : Prop) : prohibition «shimon-bar-yochai» l False i ↔ ¬l ∧ i := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold prohibition at *
  grind

end Talmud.LeavenDistinctions
