import VerifiedTalmud.Catalog

namespace Talmud.RahabConnections
open Catalog
set_option autoImplicit false

def count (p : Person) (f o n : Nat) := p=«shimon-bar-yochai» ∧ (o≤200 ∧ n+o=200+f)

theorem union (f o n : Nat) (x : count «shimon-bar-yochai» f o n) (y : 200≤f) : 200≤n ∧ f≤n ∧ n≤200+f := by
  unfold count at *
  grind

theorem threshold (f o n : Nat) (x : count «shimon-bar-yochai» f o n) : (400≤n ↔ 200+o≤f) := by
  unfold count at *
  grind

end Talmud.RahabConnections
