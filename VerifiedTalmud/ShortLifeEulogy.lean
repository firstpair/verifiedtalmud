import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:8:6. Rabbi Zeira contrasts twenty-eight years of study with the output of a scholar over one hundred years.
MODEL: Use constant annual rates only to quantify the comparison within the eulogy.
-/
namespace Talmud.ShortLifeEulogy
open Catalog

def test (v : Person) (a b : Nat) := v=«rav-zera» ∧ (100*b<28*a)

theorem criterion (a b : Nat) :
    test «rav-zera» a b ↔ 25*b<7*a := by
  simp [test] at * <;> grind

theorem boundary (b : Nat) (h : 0<b) :
    ¬test «rav-zera» (3*b) b ∧ test «rav-zera» (4*b) b := by
  simp [test] at * <;> grind

end Talmud.ShortLifeEulogy
