import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:17-18. The assembly stops refusal at the two-hair threshold while a later attempted application of Rabbi Yehuda goes beyond it.
MODEL: Model only the contested class where the attempted application would otherwise permit refusal, even after marital relations. This does not endorse the rejected practice.
-/
namespace Talmud.RefusalVoteContrast
open Catalog

def test (v : Person) (u : Prop) (x k : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (¬u ∨ x+k<2)

theorem criterion (x k : Nat) :
    test «rabbi-yehudah-b-ilai» False x k ∧ ¬test «rabbi-yehudah-b-ilai» True x k ↔ 2≤x+k := by
  simp [test] at * <;> grind

theorem boundary (x k : Nat) (_h : test «rabbi-yehudah-b-ilai» True x 0) :
    ¬test «rabbi-yehudah-b-ilai» True x k ↔ 2-x≤k := by
  simp [test] at * <;> omega

end Talmud.RefusalVoteContrast
