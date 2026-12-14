import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 41a:11-13. Rabbi Yose son of Rabbi Yehuda exempts the knowledgeable from warning but the discussion raises a separate defect in testimony.
MODEL: Combine the knowledge-or-warning screen with the independent requirement of refutability. No claim these suffice for judgment.
-/
namespace Talmud.KnowledgeWarningGap
open Catalog

def test (v : Person) (k w r : Prop) := v=«rabbi-yose-b-yehudah» ∧ ((k ∨ w) ∧ r)

theorem criterion (w r : Prop) :
    test «rabbi-yose-b-yehudah» True w r ∧ ¬test «rabbi-yose-b-yehudah» False w r ↔ ¬w ∧ r := by
  simp [test] at * <;> grind

theorem boundary (k w r : Prop) :
    test «rabbi-yose-b-yehudah» k w True ∧ ¬test «rabbi-yose-b-yehudah» k w r ↔ ¬r ∧ (k ∨ w) := by
  simp [test] at * <;> grind

end Talmud.KnowledgeWarningGap
