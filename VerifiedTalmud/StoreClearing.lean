import VerifiedTalmud.Catalog

namespace Talmud.StoreClearing
open Catalog
set_option autoImplicit false

def clears (p : Person) (n r : Nat) := p=«shmuel-(amora)» ∧ r<n

theorem room (n r k : Nat) (x : clears «shmuel-(amora)» n r) : clears «shmuel-(amora)» n (r+k) ↔ k<n-r := by
  unfold clears at *
  grind

theorem last (n r : Nat) (x : clears «shmuel-(amora)» n r) : ¬clears «shmuel-(amora)» n (r+1) ↔ n=r+1 := by
  unfold clears at *
  grind

end Talmud.StoreClearing
