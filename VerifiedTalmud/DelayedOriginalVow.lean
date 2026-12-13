import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:12. Rabbi Yonah cites Levi ben Sisi’s explanation before Rabbi of three festivals passing before immediate substitution.
MODEL: Test the proposed personal vow case before the subsequent objection. Compare counting from the original vow with restarting at substitution. Hold the threshold at three festivals.
-/
namespace Talmud.DelayedOriginalVow
open Catalog

def test (v w : Person) (a b : Nat) := v=«rabbi-yonah» ∧ w=«levi-b-sisi» ∧ (3≤a+b)

theorem criterion (a b : Nat) :
    (test «rabbi-yonah» «levi-b-sisi» a b ∧ ¬test «rabbi-yonah» «levi-b-sisi» 0 b) ↔ b<3 ∧ 3-b≤a := by
  simp [test,«rabbi-yonah»,«levi-b-sisi»] at * <;> grind

theorem boundary (a b k : Nat) (q : test «rabbi-yonah» «levi-b-sisi» a b) (h : k≤a) :
    test «rabbi-yonah» «levi-b-sisi» (a-k) (b+k) ∧ (test «rabbi-yonah» «levi-b-sisi» 0 (b+k) ↔ 3-b≤k) := by
  simp [test,«rabbi-yonah»,«levi-b-sisi»] at * <;> grind

end Talmud.DelayedOriginalVow
