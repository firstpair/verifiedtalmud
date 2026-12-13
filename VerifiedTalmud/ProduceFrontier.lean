import VerifiedTalmud.Catalog

namespace Talmud.ProduceFrontier
open Catalog
set_option autoImplicit false

def limitAt (p : Person) (a v s : Nat) := (p=«rabbi-yehudah-b-ilai» ∧ s≤a) ∨ (p=«shimon-bar-yochai» ∧ s≤v)

theorem gap (a v s : Nat) : (limitAt «shimon-bar-yochai» a v s ∧ ¬limitAt «rabbi-yehudah-b-ilai» a v s) ↔ a<s ∧ s≤v := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold limitAt at *
  grind

theorem agreement (a v : Nat) : (limitAt «rabbi-yehudah-b-ilai» a v v ∧ limitAt «shimon-bar-yochai» a v a) ↔ a=v := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold limitAt at *
  grind

end Talmud.ProduceFrontier
