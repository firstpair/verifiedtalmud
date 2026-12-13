import VerifiedTalmud.Catalog

namespace Talmud.FiveRemnants
open Catalog
set_option autoImplicit false

def counts (p : Person) (n : Nat) := p=«shimon-bar-yochai» ∧ (n=1 ∨ n=5)

theorem excluded (n : Nat) (h : counts «shimon-bar-yochai» n) : ¬(2≤n ∧ n≤4) ∧ n≤5 := by
  unfold counts at *
  grind

theorem distance (n m : Nat) (x : counts «shimon-bar-yochai» n) (y : counts «shimon-bar-yochai» m) (d : n<m) : m-n=4 ∧ m=5*n := by
  unfold counts at *
  grind

end Talmud.FiveRemnants
