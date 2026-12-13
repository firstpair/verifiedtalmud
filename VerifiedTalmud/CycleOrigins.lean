import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 39b:2-5. Rav Pappa keeps the expected day as the cycle origin. Rav Huna son of Rav Yehoshua proposes using the delayed event.
MODEL: Use offsets with a common interval. Compare only the arithmetic of the proposed clocks.
-/
namespace Talmud.CycleOrigins
open Catalog

def test (v : Person) (due actual period : Nat) := (if v=«rav-pappa» then due else actual)+period

theorem drift (d a n : Nat) :
    test «rav-huna-b-r-yehoshua» d a n-test «rav-pappa» d a n=a-d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

theorem workedCase :
    test «rav-pappa» 22 27 22=44 ∧ test «rav-huna-b-r-yehoshua» 22 27 22=49 ∧ test «rav-pappa» 22 27 22-27=17 := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

end Talmud.CycleOrigins
