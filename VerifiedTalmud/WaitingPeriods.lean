import VerifiedTalmud.Catalog

namespace Talmud.WaitingPeriods
open Catalog
set_option autoImplicit false

def months (p : Person) (n : Nat) := (p=«rav» ∧ 30≤n) ∨ (p=«rav-nachman-b-yaakov» ∧ 36≤n)

theorem interval (n : Nat) : (months «rav» n ∧ ¬months «rav-nachman-b-yaakov» n) ↔ 30≤n ∧ n<36 := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold months at *
  grind

theorem objection (n : Nat) (x : months «rav-nachman-b-yaakov» n) (k : n<120) : months «rav» n ∧ 120-n≤84 ∧ 0<120-n := by
  have distinct : «rav» ≠ «rav-nachman-b-yaakov» := by decide
  unfold months at *
  grind

end Talmud.WaitingPeriods
