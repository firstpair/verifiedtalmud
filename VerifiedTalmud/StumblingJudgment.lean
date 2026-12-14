import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 99b:14. Rabbi Meir imposes damages for the unremoved obstacle while the Sages distinguish human and heavenly accountability.
MODEL: For the reported harms compare classifying the stumble as negligence with retaining only nonjudicial accountability. The named comparison uses Rabbi Meir’s human liability for the negligence branch and the Sages’ heavenly liability for the other branch.
-/
namespace Talmud.StumblingJudgment
open Catalog

def test (v : Person) (n j h : Prop) := v=«rabbi-meir» ∧ ((j ↔ n) ∧ (¬j → h))

theorem criterion (n j h : Prop) (q : test «rabbi-meir» n j h) (r : ¬h) :
    j ∧ n := by
  simp [test] at * <;> grind

theorem boundary (n h : Prop) :
    test «rabbi-meir» n True h ∨ test «rabbi-meir» n False h ↔ n ∨ h := by
  simp [test] at * <;> grind

end Talmud.StumblingJudgment
