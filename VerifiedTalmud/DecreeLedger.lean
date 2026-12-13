import VerifiedTalmud.Catalog

namespace Talmud.DecreeLedger
open Catalog
set_option autoImplicit false

def total (p : Person) (b n : Nat) := (p=«rabbi-yose-b-chalafta» ∧ b=17 ∧ n=b+1) ∨ (p=«rabbi-meir» ∧ b=18 ∧ n+1=b+1)

theorem balance (a b m n : Nat) (x : total «rabbi-meir» a m) (y : total «rabbi-yose-b-chalafta» b n) : a=b+1 ∧ m=n ∧ n=18 := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold total at *
  grind

theorem unique (a m k : Nat) (x : total «rabbi-meir» a m) : a+1=m+k ↔ k=1 := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold total at *
  grind

end Talmud.DecreeLedger
