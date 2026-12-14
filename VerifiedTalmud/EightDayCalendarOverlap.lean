import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 84b:3-5. Rav Yehuda reports Rav’s inclusion of the next Sabbath in the uncertainty argument.
MODEL: Count Sabbaths in consecutive days starting on Sabbath. Day indices start at zero. Compare immediate and shifted windows as calendar arithmetic only.
-/
namespace Talmud.EightDayCalendarOverlap
open Catalog

def test (v w : Person) (s n d : Nat) := v=«rav-yehudah-b-yechezkel» ∧ w=«rav» ∧ (s≤d ∧ d<s+n ∧ d%7=0)

theorem criterion (d : Nat) :
    test «rav-yehudah-b-yechezkel» «rav» 0 8 d ↔ d=0 ∨ d=7 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

theorem boundary (d : Nat) :
    test «rav-yehudah-b-yechezkel» «rav» 1 8 d ↔ test «rav-yehudah-b-yechezkel» «rav» 0 8 d ∧ d≠0 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav»] at * <;> omega

end Talmud.EightDayCalendarOverlap
