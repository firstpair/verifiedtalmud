import VerifiedTalmud.Catalog

namespace Talmud.MinorWaitingStatus
open Catalog
set_option autoImplicit false

def waits (p : Person) (m e : Prop) (t : Nat) := p=«shmuel-(amora)» ∧ ((m ∧ e) ∨ 3≤t)

theorem exception (m e : Prop) (t : Nat) : (waits «shmuel-(amora)» m e t ∧ ¬ waits «shmuel-(amora)» m False t) ↔ m ∧ e ∧ t<3 := by
  unfold waits at *
  grind

theorem delay (m e : Prop) (t : Nat) (x : ¬ waits «shmuel-(amora)» m e t) : waits «shmuel-(amora)» m e (t+1) ↔ t=2 := by
  unfold waits at *
  grind

end Talmud.MinorWaitingStatus
