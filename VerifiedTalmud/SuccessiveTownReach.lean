import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:7. Rabbi Shimon ben Yohai’s travel examples prompt a question about adding an extension to another.
MODEL: Use initial reach a and two nonnegative successive increments b and c from qualifying sites on one line. Model only possible walking reach, not municipal status.
-/
namespace Talmud.SuccessiveTownReach
open Catalog

def test (v : Person) (a b c d : Nat) := v=«shimon-bar-yochai» ∧ (d≤a+b+c)

theorem criterion (a b c d : Nat) :
    test «shimon-bar-yochai» a b c d ∧ ¬test «shimon-bar-yochai» a b 0 d ↔ 0<d-(a+b) ∧ d-(a+b)≤c := by
  simp [test] at * <;> omega

theorem boundary (a b c d : Nat) (q : test «shimon-bar-yochai» a b c d) (h : ¬test «shimon-bar-yochai» a b 0 d) (k : ¬test «shimon-bar-yochai» a 0 c d) :
    0<b ∧ 0<c ∧ d-a>max b c := by
  simp [test] at * <;> omega

end Talmud.SuccessiveTownReach
