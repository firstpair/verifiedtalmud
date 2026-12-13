import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:5:18. Rabbi Shimon ben Yohai promises collective reward to one who strengthens study during public neglect.
MODEL: Formalize a sufficient condition without its converse. The reward flag denotes the collective reward described, without a numerical valuation.
-/
namespace Talmud.StudyDuringNeglect
open Catalog

def test (v : Person) (n s a : Prop) := v=«shimon-bar-yochai» ∧ ((n ∧ s → a))

theorem criterion (n s : Prop) :
    ¬test «shimon-bar-yochai» n s False ↔ n ∧ s := by
  simp [test] at * <;> grind

theorem boundary (n a : Prop) :
    test «shimon-bar-yochai» n False a ∧ ¬test «shimon-bar-yochai» n True a ↔ n ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.StudyDuringNeglect
