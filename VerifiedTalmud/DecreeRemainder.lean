import VerifiedTalmud.Catalog

namespace Talmud.DecreeRemainder
open Catalog
set_option autoImplicit false

def list (p : Person) (t r d : Nat) := p=«shimon-bar-yochai» ∧ (t=10 ∧ t+r=18+d ∧ d≤r)

theorem remainder (t r d : Nat) (x : list «shimon-bar-yochai» t r d) : r-d=8 ∧ 8≤r := by
  unfold list at *
  grind

theorem whole (t d : Nat) (x : list «shimon-bar-yochai» t 18 d) : d=t ∧ d=10 := by
  unfold list at *
  grind

end Talmud.DecreeRemainder
