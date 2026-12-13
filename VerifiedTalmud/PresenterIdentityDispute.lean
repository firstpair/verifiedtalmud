import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 2:1:6. Rabbi Ammi locates disagreement in personal presentation and Rabbi Zeira in presentation by another.
MODEL: Use the explicit opening positions. The English later appears to reverse another to personally in Zeira’s objection.
-/
namespace Talmud.PresenterIdentityDispute
open Catalog

def test (v : Person) (p j : Prop) := v=«rabbi-ammi» ∧ (¬p ∨ j) ∨ v=«rav-zera» ∧ ¬p ∧ j

theorem criterion (p j : Prop) :
    test «rabbi-ammi» p j ∧ ¬test «rav-zera» p j ↔ (p ↔ j) := by
  simp [test,«rabbi-ammi»,«rav-zera»] at * <;> grind

theorem boundary (p : Prop) :
    (test «rabbi-ammi» p True ↔ test «rabbi-ammi» p False) ↔ ¬(test «rav-zera» p True ↔ test «rav-zera» p False) := by
  simp [test,«rabbi-ammi»,«rav-zera»] at * <;> grind

end Talmud.PresenterIdentityDispute
