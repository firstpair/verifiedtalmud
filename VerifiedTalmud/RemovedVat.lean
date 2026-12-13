import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:6:2. Shmuel as reported by Rav Yehuda requires the vat to be removed.
MODEL: Test only this necessary condition for each vat in an otherwise qualifying set.
-/
namespace Talmud.RemovedVat
open Catalog

def test (v : Person) (total removed : Nat) := v=«shmuel-(amora)» ∧ total=removed

theorem pool (a b c d : Nat) (h : b≤a) (k : d≤c) :
    test «shmuel-(amora)» (a+c) (b+d) ↔ test «shmuel-(amora)» a b ∧ test «shmuel-(amora)» c d := by
  simp [test] at * <;> omega

theorem deficit (a b k : Nat) (p : b≤a) :
    test «shmuel-(amora)» a (b+k) ↔ k=a-b := by
  simp [test] at * <;> omega

end Talmud.RemovedVat
