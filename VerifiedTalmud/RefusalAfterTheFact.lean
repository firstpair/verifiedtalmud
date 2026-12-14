import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:1:12. Rav Hisda sees the Pishon precedent as evidence for recognition after the event even under the stricter school.
MODEL: Hold the refusal and reported release fixed. Assume misconduct alone cannot lift a binding prohibition. Distinguish prior permission from subsequent validity.
-/
namespace Talmud.RefusalAfterTheFact
open Catalog

def test (v : Person) (r m a : Prop) := v=«rav-chisda» ∧ (((r → (m ∨ a)) ∧ (¬a → ¬(r ∧ m))))

theorem criterion (r m a : Prop) (q : test «rav-chisda» r m a) (h : r) :
    a ∧ test «rav-chisda» r (¬m) a := by
  simp [test] at * <;> grind

theorem boundary (r m : Prop) :
    test «rav-chisda» r m False ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.RefusalAfterTheFact
