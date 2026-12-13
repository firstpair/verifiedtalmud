import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:9:9. A father replaces the vegetables in the recipients’ hands with twice as much already tithed.
MODEL: Measure returned and replacement quantities uniformly. No assumption of an obligatory rate.
-/
namespace Talmud.DoubledTitheGift
open Catalog

def test (x y : Nat) := y=2*x

theorem criterion (x y : Nat) (h : test x y) :
    x≤y ∧ y-x=x ∧ y%2=0 := by
  simp [test] at * <;> omega

theorem boundary (x y a b : Nat) (h : test x y) (k : test a b) :
    test (x+a) (y+b) ∧ (y=b ↔ x=a) := by
  simp [test] at * <;> grind

end Talmud.DoubledTitheGift
