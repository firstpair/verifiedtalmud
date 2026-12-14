import VerifiedTalmud.Catalog

namespace Talmud.RecoveryAndLoss
open Catalog
set_option autoImplicit false

def balance (p : Person) (v r l : Nat) := p=«shmuel-(amora)» ∧ (r≤v ∧ l+r=v)

theorem exposure (v r l : Nat) (x : balance «shmuel-(amora)» v r l) : (l=0 ↔ r=v) ∧ (0<l ↔ r<v) := by
  unfold balance at *
  grind

theorem contrast (v r l s t : Nat) (x : balance «shmuel-(amora)» v r l) (y : balance «shmuel-(amora)» v s t) (a : r<s) : t<l ∧ l-t=s-r := by
  unfold balance at *
  grind

end Talmud.RecoveryAndLoss
