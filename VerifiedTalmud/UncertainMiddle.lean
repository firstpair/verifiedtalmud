import VerifiedTalmud.Catalog

namespace Talmud.UncertainMiddle
open Catalog
set_option autoImplicit false

def possible (p : Person) (n : Nat) (t : Prop) := p=«shmuel-(amora)» ∧ (n=1 → t) ∧ (n=3 → ¬t)

theorem openMiddle (n : Nat) (h : 1≤n ∧ n≤3) : possible «shmuel-(amora)» n True ∧ possible «shmuel-(amora)» n False ↔ n=2 := by
  unfold possible at *
  grind

theorem ordered (n m : Nat) (h : 1≤n ∧ m≤3) (x : possible «shmuel-(amora)» n False) (y : possible «shmuel-(amora)» m True) : m≤n := by
  unfold possible at *
  grind

end Talmud.UncertainMiddle
