import VerifiedTalmud.Catalog

namespace Talmud.WeeklyBalance
open Catalog
set_option autoImplicit false

def debt (p : Person) (k weeks : Nat) :=
  if p = «rabbi-yose-b-chalafta» then 7*weeks-k else 0

theorem onset (k n : Nat) :
    0 < debt «rabbi-yose-b-chalafta» k n ↔ k/7 < n := by
  simp [debt]
  omega

theorem future (k n x : Nat) (h : k ≤ 7*n) :
    debt «rabbi-yose-b-chalafta» k (n+x) = debt «rabbi-yose-b-chalafta» k n + 7*x := by
  simp [debt]
  omega

end Talmud.WeeklyBalance
