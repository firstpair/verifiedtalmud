import VerifiedTalmud.Catalog

namespace Talmud.OrphanChronology
open Catalog
set_option autoImplicit false

def sequence (p : Person) (c b m : Nat) := p=«mordekhai» ∧ (c<b ∧ b≤m)

theorem loss (c b m : Nat) (x : sequence «mordekhai» c b m) : c<m ∧ m-c=(b-c)+(m-b) := by
  unfold sequence at *
  grind

theorem boundary (c b m : Nat) (h : sequence «mordekhai» c b m) : m-c=b-c ↔ m=b := by
  unfold sequence at *
  grind

end Talmud.OrphanChronology
