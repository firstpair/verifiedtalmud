import VerifiedTalmud.Catalog

namespace Talmud.ScholarFraction
open Catalog
set_option autoImplicit false

def measure (p : Person) (t n : Nat) := (p=«rav» ∧ t=8*(8*n)) ∨ (p=«rav-nahman-b-yitzhak» ∧ n=0)

theorem contrast (t n : Nat) (h : 0<t) (x : measure «rav» t n) : 0<n ∧ ¬measure «rav-nahman-b-yitzhak» t n := by
  have distinct : «rav» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold measure at *
  grind

theorem precision (t n : Nat) (h : measure «rav» t n) : (t<64 ↔ n=0) ∧ (n=1 ↔ t=64) := by
  have distinct : «rav» ≠ «rav-nahman-b-yitzhak» := by decide
  unfold measure at *
  grind

end Talmud.ScholarFraction
