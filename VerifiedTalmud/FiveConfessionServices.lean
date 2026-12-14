import VerifiedTalmud.Catalog

namespace Talmud.FiveConfessionServices
open Catalog
set_option autoImplicit false

def schedule (e m s n c : Nat) := (e<m ∧ m<s ∧ s<n ∧ n<c)

theorem span (e m s n c : Nat) (x : schedule e m s n c) : e+4≤c ∧ m+2≤n := by
  unfold schedule at *
  grind

theorem minimum (e m s n c : Nat) (x : schedule e m s n c) (k : c=e+4) : m=e+1 ∧ s=m+1 ∧ n=s+1 := by
  unfold schedule at *
  grind

end Talmud.FiveConfessionServices
