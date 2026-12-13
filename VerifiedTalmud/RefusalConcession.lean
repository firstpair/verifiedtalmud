import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:11-12. Rabbi Yehuda’s extended opportunity for refusal is subject to the stated post-threshold exception.
MODEL: After the initial threshold test the remaining opportunity before the later cutoff, distinguishing the additional legal event from mere elapsed time.
-/
namespace Talmud.RefusalConcession
open Catalog

def test (v : Person) (l e : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬l ∧ ¬e)

theorem criterion (l e : Prop) :
    test «rabbi-yehudah-b-ilai» l False ∧ ¬test «rabbi-yehudah-b-ilai» l e ↔ ¬l ∧ e := by
  simp [test] at * <;> grind

theorem boundary (l e : Prop) :
    ¬test «rabbi-yehudah-b-ilai» l e ∧ test «rabbi-yehudah-b-ilai» False e ↔ l ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.RefusalConcession
