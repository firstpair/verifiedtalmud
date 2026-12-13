import VerifiedTalmud.Catalog

namespace Talmud.OwnershipAnalogy
open Catalog
set_option autoImplicit false

def limit (p : Person) (a o : Prop) := (p=«shimon-bar-yochai» ∨ p=«rav») ∧ (a → o)

theorem joint (s j o : Prop) : (limit «shimon-bar-yochai» s o ∧ limit «rav» j o) ↔ ((s ∨ j) → o) := by
  have distinct : «shimon-bar-yochai» ≠ «rav» := by decide
  unfold limit at *
  grind

theorem distinct (o : Prop) : (∃ s j : Prop, limit «shimon-bar-yochai» s o ∧ limit «rav» j o ∧ ¬(s ↔ j)) ↔ o := by
  have distinct : «shimon-bar-yochai» ≠ «rav» := by decide
  unfold limit at *
  constructor
  · grind
  · intro hyp
    exact ⟨True, False, by grind⟩

end Talmud.OwnershipAnalogy
