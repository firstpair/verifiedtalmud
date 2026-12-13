import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 53a:15. Rabbi Yehuda counts only one ground where the first opinion counts two for the same maternal relationship.
MODEL: Count offerings in independent files. Hold single-ground cases constant.
-/
namespace Talmud.OverlappingProhibitions
open Catalog

def test (v : Person) (single overlap total : Nat) := v=«rabbi-yehudah-b-ilai» ∧ total=single+overlap

theorem criterion (s o t : Nat) (h : test «rabbi-yehudah-b-ilai» s o t) :
    s+2*o-t=o ∧ (s+2*o=2*t ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (s o t x y : Nat) (h : test «rabbi-yehudah-b-ilai» s o t) (k : test «rabbi-yehudah-b-ilai» x y t) :
    s+2*o<x+2*y ↔ o<y := by
  simp [test] at * <;> grind

end Talmud.OverlappingProhibitions
