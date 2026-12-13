import VerifiedTalmud.Catalog

namespace Talmud.JointService
open Catalog
set_option autoImplicit false

def liable (p : Person) (n : Nat) := p=«rabbi-yose-b-chalafta» ∧ n=1 ∨ p=«shimon-bar-yochai» ∧ (n=1 ∨ n=2)

theorem joint (n : Nat) : liable «shimon-bar-yochai» n ∧ ¬liable «rabbi-yose-b-chalafta» n ↔ n=2 := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold liable at *
  grind

theorem common (n : Nat) : liable «rabbi-yose-b-chalafta» n ∧ liable «shimon-bar-yochai» n ↔ n=1 := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold liable at *
  grind

end Talmud.JointService
