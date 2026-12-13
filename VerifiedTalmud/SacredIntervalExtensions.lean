import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 81b:2-3. The baraita requires adding ordinary time at both ends of the sacred interval.
MODEL: Use discrete units with inner boundaries a and b and observed outer boundaries x and y. This assumes no particular minimum unit in practice.
-/
namespace Talmud.SacredIntervalExtensions
open Catalog

def test (a b x y : Nat) := x<a ∧ a≤b ∧ b<y

theorem criterion (a b x y : Nat) (q : test a b x y) :
    b-a+2≤y-x ∧ y-x=(a-x)+(b-a)+(y-b) := by
  simp [test] at * <;> omega

theorem boundary (a b x y : Nat) (q : test a b x y) :
    y-x=b-a+2 ↔ x+1=a ∧ b+1=y := by
  simp [test] at * <;> omega

end Talmud.SacredIntervalExtensions
