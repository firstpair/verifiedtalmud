import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 20a:20. Rav Dimi reverses the direction of the reported rule for changing the presumptive date.
MODEL: For a collection of months modeled independently let e unseen cases be advanced and d seen cases delayed. Track only proposed changes through the stated procedure, using the English day numbers.
-/
namespace Talmud.DimiLunarDirections
open Catalog

def test (v : Person) (u e d : Nat) := v=«rav-dimi-of-nehardea» ∧ (e≤u ∧ d=0)

theorem criterion (u e d : Nat) (h : test «rav-dimi-of-nehardea» u e d) :
    30*e+31*(u-e)+d=31*u-e ∧ 30*u≤31*u-e := by
  simp [test] at * <;> grind

theorem boundary (u e d x y : Nat) (h : test «rav-dimi-of-nehardea» u e d) (q : test «rav-dimi-of-nehardea» u x y) :
    31*u-e=31*u-x ↔ e=x ∧ d=y := by
  simp [test] at * <;> grind

end Talmud.DimiLunarDirections
