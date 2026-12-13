import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 7:6:1. Rabbi Yehuda counts one ground rather than two for the stated overlapping family categories.
MODEL: Aggregate separate cases with one common charge and the disputed second ground, without deriving penalties.
-/
namespace Talmud.OverlappingKinshipCounts
open Catalog

def test (v : Person) (x y n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (n=x+y)

theorem criterion (x y n : Nat) (h : test «rabbi-yehudah-b-ilai» x y n) :
    2*x+y-n=x ∧ (n=2*x+y ↔ x=0) := by
  simp [test] at * <;> grind

theorem boundary (x y n k : Nat) (h : test «rabbi-yehudah-b-ilai» x y n) (q : k≤y) :
    test «rabbi-yehudah-b-ilai» (x+k) (y-k) n ∧ 2*(x+k)+(y-k)=2*x+y+k := by
  simp [test] at * <;> grind

end Talmud.OverlappingKinshipCounts
