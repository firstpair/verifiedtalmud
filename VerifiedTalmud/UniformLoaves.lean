import VerifiedTalmud.Catalog

namespace Talmud.UniformLoaves
open Catalog
set_option autoImplicit false

def oven (p : Person) (l r : Nat) := l+r=10 ∧ ((p=«rav-pappa» ∧ (l=0 ∨ r=0)) ∨ (p=«shimon-bar-yochai» ∧ (l=0 ∨ r=0 ∨ l=r)))

theorem gap (l r : Nat) : oven «shimon-bar-yochai» l r ∧ ¬oven «rav-pappa» l r ↔ l=5 ∧ r=5 := by
  have distinct : «rav-pappa» ≠ «shimon-bar-yochai» := by decide
  unfold oven at *
  grind

theorem uniform (l r : Nat) (x : oven «rav-pappa» l r) : oven «shimon-bar-yochai» l r ∧ (l=10 ↔ r=0) := by
  have distinct : «rav-pappa» ≠ «shimon-bar-yochai» := by decide
  unfold oven at *
  grind

end Talmud.UniformLoaves
