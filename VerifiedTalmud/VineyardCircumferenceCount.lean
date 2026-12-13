import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:1:7. Rabbi Zeira draws a perimeter inference from three rows of three as contrasted with two rows of three.
MODEL: Compare only these arrangements and the stated inside and outside distances. Represent a single outside line of three as one row, without requiring all rows to be fenced.
-/
namespace Talmud.VineyardCircumferenceCount
open Catalog

def test (v : Person) (r n : Nat) := v=«rav-zera» ∧ ((r=2 ∨ r=3) ∧ n=r*3)

theorem criterion (r n : Nat) (q : test «rav-zera» r n) :
    (6<n ↔ r=3) ∧ n≤9 := by
  simp [test] at * <;> grind

theorem boundary (r n : Nat) (q : test «rav-zera» r n) (h : 6<n) :
    n-3=6 ∧ 3*3=n := by
  simp [test] at * <;> grind

end Talmud.VineyardCircumferenceCount
