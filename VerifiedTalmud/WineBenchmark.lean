import VerifiedTalmud.Catalog

namespace Talmud.WineBenchmark
open Catalog
set_option autoImplicit false

def portions (p : Person) (n : Nat) :=
  if p = «rabbi-akiva» then n else 2 * n

theorem ravAlignment (n : Nat) :
    portions «rav» n = 2 * n ∧
    (portions «rav» n = portions «rabbi-akiva» n ↔ n = 0) := by
  simp [portions, show «rav» ≠ «rabbi-akiva» by decide]
  omega

theorem wineTest (stock n : Nat) :
    (portions «rabbi-akiva» n ≤ stock ∧ stock < portions «rav» n) ↔
    n ≤ stock ∧ stock / 2 < n := by
  simp [portions, show «rav» ≠ «rabbi-akiva» by decide]
  omega

end Talmud.WineBenchmark
