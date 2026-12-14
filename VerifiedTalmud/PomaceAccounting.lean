import VerifiedTalmud.Catalog

namespace Talmud.PomaceAccounting
open Catalog
set_option autoImplicit false

def batch (p : Person) (b w j : Nat) := p=«rava» ∧ (0<b ∧ w=3*b ∧ w+j=4*b)

theorem fourth (b w j : Nat) (x : batch «rava» b w j) : 4*j=w+j ∧ w=3*j ∧ 0<j := by
  unfold batch at *
  grind

theorem loss (b w j l q : Nat) (x : batch «rava» b w j) (h : 0<l ∧ l≤w) (y : (w-l)+q=4*b) : j<q ∧ q-j=l ∧ w-l<3*q := by
  unfold batch at *
  grind

end Talmud.PomaceAccounting
