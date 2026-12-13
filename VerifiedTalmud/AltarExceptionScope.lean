import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:11:6. Rabbi Yehuda’s private offering distinction challenges the exhaustive reading of the Passover exception.
MODEL: Count categories distinguishing public and private altars. Hold the named Passover exception fixed and test an additional distinct category.
-/
namespace Talmud.AltarExceptionScope
open Catalog

def test (v : Person) (p n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<p ∧ n=1+p)

theorem criterion (p n : Nat) (h : test «rabbi-yehudah-b-ilai» p n) :
    1<n ∧ n-1=p := by
  simp [test] at * <;> grind

theorem boundary (p n : Nat) (h : test «rabbi-yehudah-b-ilai» p n) :
    n≤2 ↔ p=1 := by
  simp [test] at * <;> grind

end Talmud.AltarExceptionScope
