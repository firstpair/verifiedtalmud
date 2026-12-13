import VerifiedTalmud.Catalog

namespace Talmud.PrivateCompany
open Catalog
set_option autoImplicit false

def company (p : Person) (kin : Nat) := p = «shimon-bar-yochai» ∧ kin ≤ 2
def residence (p : Person) (kin : Nat) := p = «shimon-bar-yochai» ∧ kin < 2

theorem boundary (k : Nat) : company «shimon-bar-yochai» k ∧ ¬residence «shimon-bar-yochai» k ↔ k = 2 := by
  simp [company, residence]
  omega

theorem infer (x y : Nat) (h : company «shimon-bar-yochai» x) (j : company «shimon-bar-yochai» y)
    (d : x ≠ y) : residence «shimon-bar-yochai» x ∨ residence «shimon-bar-yochai» y := by
  simp [company, residence] at *
  omega

end Talmud.PrivateCompany
