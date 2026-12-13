import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 95a:4-6. Reish Lakish uses portions smaller than three by three. The reply invokes the parent robe’s significance.
MODEL: Test whether an axis-aligned integer rectangle contains a three-by-three square, not an area test. No conclusion for ordinary thick cloth.
-/
namespace Talmud.RobeSquares
open Catalog

def test (v : Person) (width height : Nat) := v=«rabbi-shimon-b-lakish» ∧ ¬(3≤width ∧ 3≤height)

theorem strip (a b : Nat) :
    test «rabbi-shimon-b-lakish» a b ↔ min a b<3 := by
  simp [test] at * <;> omega

theorem area (n : Nat) (h : 9≤n) :
    test «rabbi-shimon-b-lakish» 1 n ∧ 3*3≤1*n := by
  simp [test] at * <;> omega

end Talmud.RobeSquares
