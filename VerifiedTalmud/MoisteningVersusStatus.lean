import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:10:5. Rabbi Ila distinguishes ordinary produce and terumah while the colleagues focus on moistening.
MODEL: Compare grounds for withholding assistance. Hold the relevant activity and impurity concern fixed. A selector chooses the colleagues’ explanation.
-/
namespace Talmud.MoisteningVersusStatus
open Catalog

def test (v : Person) (t m c : Prop) := v=«rabbi-ila-jerusalem» ∧ ((c ∧ m ∨ ¬c ∧ t))

theorem criterion (t m : Prop) :
    (test «rabbi-ila-jerusalem» t m True ↔ test «rabbi-ila-jerusalem» t m False) ↔ (m ↔ t) := by
  simp [test] at * <;> grind

theorem boundary (t : Prop) :
    test «rabbi-ila-jerusalem» t True True ∧ ¬test «rabbi-ila-jerusalem» t False True ∧ (test «rabbi-ila-jerusalem» t True False ↔ test «rabbi-ila-jerusalem» t False False) := by
  simp [test] at * <;> grind

end Talmud.MoisteningVersusStatus
