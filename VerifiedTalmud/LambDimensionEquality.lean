import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 87a:17. Rabbi Yehuda describes the preferred lambs as equally tall and broad.
MODEL: Use positive dimensions in a common whole unit. Assess each lamb individually, without treating the measure as a universal validity condition.
-/
namespace Talmud.LambDimensionEquality
open Catalog

def test (v : Person) (h w : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<h ∧ h=w)

theorem criterion (h w x y : Nat) (q : test «rabbi-yehudah-b-ilai» h w) (r : 0<x) :
    test «rabbi-yehudah-b-ilai» (h+x) (w+y) ↔ test «rabbi-yehudah-b-ilai» x y := by
  simp [test] at * <;> grind

theorem boundary (h w x y : Nat) (q : test «rabbi-yehudah-b-ilai» (h+x) (w+y)) (r : w<h) :
    x<y ∧ h-w=y-x ∧ ¬test «rabbi-yehudah-b-ilai» x y := by
  simp [test] at * <;> grind

end Talmud.LambDimensionEquality
