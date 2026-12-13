import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:2:3. Rabbi Zeira explains treating prized Median wheat like the other seeds with a two-unit measure.
MODEL: Use whole kernels of a single kind counted in one act. No cross-kind combination is assumed.
-/
namespace Talmud.MedianWheatPair
open Catalog

def test (v : Person) (x : Nat) := v=«rav-zera» ∧ (2≤x)

theorem criterion (x y : Nat) :
    test «rav-zera» (x+y) ∧ ¬test «rav-zera» x ∧ ¬test «rav-zera» y ↔ x=1 ∧ y=1 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : test «rav-zera» x) :
    test «rav-zera» (x-y) ↔ y≤x-2 := by
  simp [test] at * <;> grind

end Talmud.MedianWheatPair
