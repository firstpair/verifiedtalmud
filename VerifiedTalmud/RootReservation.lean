import VerifiedTalmud.Catalog

namespace Talmud.RootReservation
open Catalog
set_option autoImplicit false

def tree (p : Person) (l r : Prop) := (p=«shimon-bar-yochai» ∧ ¬l ∧ ¬r) ∨ (p=«rav-huna» ∧ l ∧ r)

theorem soil (l r : Prop) : (tree «shimon-bar-yochai» l r ∨ tree «rav-huna» l r) → (l ↔ r) := by
  have distinct : «shimon-bar-yochai» ≠ «rav-huna» := by decide
  unfold tree at *
  grind

theorem replant (l r : Prop) (h : tree «rav-huna» l r) : tree «shimon-bar-yochai» (¬l) (¬r) ∧ ¬tree «shimon-bar-yochai» (¬l) r := by
  have distinct : «shimon-bar-yochai» ≠ «rav-huna» := by decide
  unfold tree at *
  grind

end Talmud.RootReservation
