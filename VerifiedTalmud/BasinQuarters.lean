import VerifiedTalmud.Catalog

namespace Talmud.BasinQuarters
open Catalog
set_option autoImplicit false

def demand (p : Person) (n : Nat) :=
  if p = «rabbi-yehudah-b-ilai» then n else 2 * n

theorem residual (stock n : Nat) (enough : 2 * n ≤ stock) :
    stock - demand «rabbi-yehudah-b-ilai» n = (stock - 2 * n) + n := by
  simp [demand]
  omega

theorem capacity (stock n : Nat) :
    (demand «rabbi-yehudah-b-ilai» n ≤ stock ∧ stock < 2 * n) ↔
    stock / 2 < n ∧ n ≤ stock := by
  simp [demand]
  omega

end Talmud.BasinQuarters
