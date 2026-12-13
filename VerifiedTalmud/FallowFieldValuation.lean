import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:8:11. Rabbi Meir interprets the field agreement through the promised compensation for leaving it fallow.
MODEL: Fix the default and take the assessed potential as fully payable. Split the assessment over two plots without double counting.
-/
namespace Talmud.FallowFieldValuation
open Catalog

def test (v : Person) (x y p : Nat) := v=«rabbi-meir» ∧ (x+y=p)

theorem criterion (x y p : Nat) (h : test «rabbi-meir» x y p) :
    p-x=y ∧ (p=x ↔ y=0) := by
  simp [test] at * <;> grind

theorem boundary (x y a b p : Nat) (h : test «rabbi-meir» x y p) (q : test «rabbi-meir» a b p) :
    x<a ↔ b<y := by
  simp [test] at * <;> grind

end Talmud.FallowFieldValuation
