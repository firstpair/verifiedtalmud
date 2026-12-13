import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 23a:14-15. The resolution requires judicial agreement on both views and adds litigant agreement for Rabbi Meir.
MODEL: Track the two judges separately, with a single flag for litigant assent. Consent addresses just selection of the third judge.
-/
namespace Talmud.ThirdJudgeChoice
open Catalog

def test (v : Person) (a b l : Prop) := v=«rabbi-meir» ∧ (a ∧ b ∧ l)

theorem criterion (a b l : Prop) :
    (a ∧ b) ∧ ¬test «rabbi-meir» a b l ↔ a ∧ b ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (a b l : Prop) :
    (test «rabbi-meir» a b l ↔ test «rabbi-meir» a b (¬l)) ↔ ¬a ∨ ¬b := by
  simp [test] at * <;> grind

end Talmud.ThirdJudgeChoice
