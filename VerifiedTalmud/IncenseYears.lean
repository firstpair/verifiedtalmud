import VerifiedTalmud.Catalog

namespace Talmud.IncenseYears
open Catalog
set_option autoImplicit false

def batch (t n r : Nat) := ((t=60 ∨ t=70) ∧ r+r=n)

theorem scale (t n r : Nat) (x : batch t n r) (h : 0<n) : r<n ∧ n-r=r ∧ 3*r>n := by
  unfold batch at *
  grind

theorem accrual (t n r a b : Nat) (x : batch t n r) (h : 0<n) (y : 60*a=r) (z : 70*b=r) : 6*a=7*b ∧ b<a := by
  unfold batch at *
  grind

end Talmud.IncenseYears
