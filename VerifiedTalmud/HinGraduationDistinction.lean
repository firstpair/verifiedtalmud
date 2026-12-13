import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 80b:5. Rav Kahana invokes the distinct markings on a hin as an alternative reading of the lime example.
MODEL: Model three distinct positive graduations sorted by height in discrete units bounded by the vessel. This tests distinguishability only and assigns no exact amounts or disputed personal identity.
-/
namespace Talmud.HinGraduationDistinction
open Catalog

def test (x y z n : Nat) := 0<x ∧ x<y ∧ y<z ∧ z≤n

theorem criterion (x y z n : Nat) (q : test x y z n) :
    3≤n ∧ 1<y ∧ y<n := by
  simp [test] at * <;> omega

theorem boundary (x y z : Nat) (q : test x y z 3) :
    x=1 ∧ y=2 ∧ z=3 := by
  simp [test] at * <;> omega

end Talmud.HinGraduationDistinction
