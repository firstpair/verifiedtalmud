import VerifiedTalmud.Catalog

namespace Talmud.FirstFestivalGap
open Catalog
set_option autoImplicit false

def waiting (p : Person) (k n : Nat) := p=«shimon-bar-yochai» ∧ (k≤2 ∧ 1≤n ∧ n<k+3)

theorem window (k n : Nat) (x : waiting «shimon-bar-yochai» k n) : n≤4 ∧ (n=4 → k=2) := by
  unfold waiting at *
  grind

theorem last (k : Nat) (x : k≤2) : waiting «shimon-bar-yochai» k (k+2) ∧ ¬waiting «shimon-bar-yochai» k (k+3) ∧ waiting «shimon-bar-yochai» k 1 := by
  unfold waiting at *
  grind

end Talmud.FirstFestivalGap
