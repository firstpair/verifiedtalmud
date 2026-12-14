import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 93a:13-15. Both reported possession histories begin with seventy-five, then add different remainders.
MODEL: Test whether a first tranche shared equally by three and the reported residual tranches determine consistent estate totals, without deriving final awards.
-/
namespace Talmud.StagedPossessionResiduals
open Catalog

def test (a x y : Nat) := 3*a+x=200 ∧ 3*a+y=300

theorem criterion (a x y : Nat) (q : test a x y) :
    y=x+100 ∧ (x=125 ↔ y=225) := by
  simp [test] at * <;> grind

theorem boundary (a x y : Nat) (q : test a x y) :
    (x=125 ∨ y=225) ↔ a=25 := by
  simp [test] at * <;> grind

end Talmud.StagedPossessionResiduals
