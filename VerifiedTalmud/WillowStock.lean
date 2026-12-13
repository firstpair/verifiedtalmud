import VerifiedTalmud.Catalog

namespace Talmud.WillowStock
open Catalog
set_option autoImplicit false

def sets (p : Person) (branches : Nat) :=
  if p = «rav-nachman-b-yaakov» then branches / 3 else branches

theorem reconstruction (n k : Nat) :
    sets «rav-nachman-b-yaakov» n = k ↔
      3*k ≤ sets «rav-sheshet» n ∧ sets «rav-sheshet» n ≤ 3*k+2 := by
  simp [sets,show «rav-sheshet» ≠ «rav-nachman-b-yaakov» by decide]
  omega

theorem next (n : Nat) :
    sets «rav-nachman-b-yaakov» (n+1) > sets «rav-nachman-b-yaakov» n ↔ n%3=2 := by
  simp [sets]
  omega

end Talmud.WillowStock
