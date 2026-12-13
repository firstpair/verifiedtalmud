import VerifiedTalmud.Catalog

namespace Talmud.TorahTurns
open Catalog
set_option autoImplicit false

def sequence (p : Person) (c l i : Nat) := p=«shimon-bar-yochai» ∧ (c<l ∧ l<i)

theorem span (c l i : Nat) (x : sequence «shimon-bar-yochai» c l i) : c+2≤i ∧ ¬sequence «shimon-bar-yochai» i l c := by
  unfold sequence at *
  grind

theorem tight (c l i : Nat) (x : sequence «shimon-bar-yochai» c l i) (y : i=c+2) : l=c+1 ∧ i=l+1 := by
  unfold sequence at *
  grind

end Talmud.TorahTurns
