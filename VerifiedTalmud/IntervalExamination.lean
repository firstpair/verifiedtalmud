import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 48b:9-10. Rabbi Yehuda excludes examination in the intervening period. Rabbi Shimon permits examination there while the text limits reliance.
MODEL: Model examination only, with an abstract half-open middle interval. Do not infer lenient reliance.
-/
namespace Talmud.IntervalExamination
open Catalog

def test (v : Person) (lo hi t : Nat) := v=«shimon-bar-yochai» ∨ t<lo ∨ hi≤t

theorem gap (a b t : Nat) :
    (test «shimon-bar-yochai» a b t ∧ ¬test «rabbi-yehudah-b-ilai» a b t) ↔ a≤t ∧ t<b := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

theorem returnAfterGap (a b s t : Nat) (h : ¬test «rabbi-yehudah-b-ilai» a b s) (k : s≤t) :
    test «rabbi-yehudah-b-ilai» a b t ↔ b≤t := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> omega

end Talmud.IntervalExamination
