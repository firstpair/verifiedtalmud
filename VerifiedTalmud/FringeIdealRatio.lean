import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 39a:8. Rav’s reported ideal divides the fringe into a wound third and two loose thirds.
MODEL: Use integral lengths with positive total and distinguish this ideal from mere validity, which the report also grants to majority winding.
-/
namespace Talmud.FringeIdealRatio
open Catalog

def test (v : Person) (x y : Nat) := v=«rav» ∧ (0<x+y ∧ 3*x=x+y ∧ 3*y=2*(x+y))

theorem criterion (x y : Nat) :
    test «rav» x y ↔ x>0 ∧ y=2*x := by
  simp [test] at * <;> omega

theorem boundary (x y a b : Nat) (h : test «rav» x y) (q : test «rav» a b) (t : x+y=a+b) :
    x=a ∧ y=b ∧ x<y := by
  simp [test] at * <;> omega

end Talmud.FringeIdealRatio
