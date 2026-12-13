import VerifiedTalmud.Catalog

namespace Talmud.LeadersWork
open Catalog
set_option autoImplicit false

def publicWork (p : Person) (l w : Prop) (n : Nat) := p=«shmuel-(amora)» ∧ (l ∧ w ∧ 3≤n)

theorem third (l w : Prop) (n : Nat) : (publicWork «shmuel-(amora)» l w (n+1) ∧ ¬publicWork «shmuel-(amora)» l w n) ↔ l ∧ w ∧ n=2 := by
  unfold publicWork at *
  grind

theorem departure (l w : Prop) (n k : Nat) (x : publicWork «shmuel-(amora)» l w n) : ¬publicWork «shmuel-(amora)» l w (n-k) ↔ n<k+3 := by
  unfold publicWork at *
  grind

end Talmud.LeadersWork
