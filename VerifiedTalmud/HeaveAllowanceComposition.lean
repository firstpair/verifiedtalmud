import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 5:3:4. Rabbi Tarfon assigns the whole allowance as teruma while Rabbi Akiva divides it equally.
MODEL: Normalize the obligation to twice n indivisible units. Track teruma t and ordinary food o before considering any alternative exchange tariff.
-/
namespace Talmud.HeaveAllowanceComposition
open Catalog

def test (v : Person) (n t o : Nat) := t+o=2*n ∧ (v=«rabbi-tarfon» ∧ o=0 ∨ v=«rabbi-akiva» ∧ o=t)

theorem criterion (n t o : Nat) (h : test «rabbi-tarfon» n t o) :
    test «rabbi-akiva» n (t-n) (o+n) ∧ t=2*n := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (n t o k : Nat) (h : test «rabbi-akiva» n t o) :
    test «rabbi-tarfon» n (t+k) (o-k) ↔ k=n := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.HeaveAllowanceComposition
