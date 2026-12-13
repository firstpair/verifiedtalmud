import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 86a:10-11. The two Shushan measures each add half a fingerbreadth to the preceding standard beginning with Moses’ cubit.
MODEL: Use half-finger units and compare repeated equal counts, leaving the assignment to different crafts open.
-/
namespace Talmud.ShushanCubits
open Catalog

def test (v : Person) (m x y : Nat) := v=«moses» ∧ (x=m+1 ∧ y=x+1)

theorem criterion (m x y : Nat) (q : test «moses» m x y) :
    y=m+2 ∧ 2*x=m+y := by
  simp [test] at * <;> grind

theorem boundary (m x y n : Nat) (q : test «moses» m x y) :
    n*y-n*m=2*n ∧ n*x-n*m=n := by
  rw [q.2.2, q.2.1]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

end Talmud.ShushanCubits
