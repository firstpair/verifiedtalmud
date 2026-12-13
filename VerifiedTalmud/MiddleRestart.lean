import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34a:6-9. Rav Huna treats all the middle blessings as one blessing in responding to the objection.
MODEL: Count indices from zero within the middle group only. Contrast restarting at the error with returning to the group’s beginning.
-/
namespace Talmud.MiddleRestart
open Catalog

def test (v : Person) (error noticed : Nat) := if v=«rav-huna» then noticed+1 else noticed-error+1

theorem cost (e n : Nat) (h : e≤n) :
    test «rav-huna» e n-(n-e+1)=e := by
  simp [test] at * <;> omega

theorem twice (e n : Nat) (h : e≤n) :
    test «rav-huna» e n≥2*(n-e+1) ↔ n<2*e := by
  simp [test] at * <;> omega

end Talmud.MiddleRestart
