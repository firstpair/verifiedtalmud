import VerifiedTalmud.Catalog

namespace Talmud.RoyalGreeting
open Catalog
set_option autoImplicit false

def pause (k n : Nat) := (2≤n ∧ n≤3 ∧ 1≤k ∧ k<n)

theorem opportunities (k n : Nat) (h : pause k n) : (k=1 ∨ k=2) ∧ (k=2 → n=3) := by
  unfold pause at *
  grind

theorem immediate (n : Nat) (x : 2≤n) (y : n≤3) : pause 1 n ∧ ¬pause 0 n ∧ ¬pause n n := by
  unfold pause at *
  grind

end Talmud.RoyalGreeting
