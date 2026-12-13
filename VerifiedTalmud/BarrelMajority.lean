import VerifiedTalmud.Catalog

namespace Talmud.BarrelMajority
open Catalog
set_option autoImplicit false

def stillClosed (p : Person) (total opened : Nat) :=
  p = «rabbi-oshaya» ∧ opened < total

theorem eitherCount (total : Nat) (h : total=150 ∨ total=151) :
    total < 2*100 ∧ stillClosed «rabbi-oshaya» total 100 ∧
    (total-100=50 ∨ total-100=51) := by
  unfold stillClosed at *
  grind

theorem majorityNotEnough (n k : Nat) (_x : n < 2*k) (y : k ≤ n) :
    ¬stillClosed «rabbi-oshaya» n k ↔ n=k := by
  unfold stillClosed at *
  grind

end Talmud.BarrelMajority
