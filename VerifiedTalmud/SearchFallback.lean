import VerifiedTalmud.Catalog

namespace Talmud.SearchFallback
open Catalog
set_option autoImplicit false

def checks (p : Person) (n m : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (n=1 ∧ m=2)

theorem later (n m : Nat) (x : checks «rabbi-yehudah-b-ilai» n m) : m>n ∧ m+n=3 := by
  unfold checks at *
  grind

theorem fallback (n m r : Nat) (h : checks «rabbi-yehudah-b-ilai» n m) (y : r=1) : 0<r ∧ r≤m ∧ r<n+m := by
  unfold checks at *
  grind

end Talmud.SearchFallback
