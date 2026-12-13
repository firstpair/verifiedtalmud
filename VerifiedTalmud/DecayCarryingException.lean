import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 23a:6-8. Rabbi Yose bar Hanina preserves carrying impurity while Rabbi Hiyya’s congealed mass excludes it.
MODEL: Test the proposed decay exception under the qualifying view in the text. Hold the majority rule for contact fixed, model carrying as preserved except in qualifying decay, and leave the pending objection open.
-/
namespace Talmud.DecayCarryingException
open Catalog

def test (v w : Person) (d c f : Prop) := v=«rabbi-yose-b-chanina» ∧ w=«rabbi-chiyya» ∧ (¬c ∧ (f ↔ ¬d))

theorem criterion (d c f : Prop) (q : test «rabbi-yose-b-chanina» «rabbi-chiyya» d c f) :
    (c ↔ f) ↔ d := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-chiyya»] at * <;> grind

theorem boundary (d c f : Prop) (q : test «rabbi-yose-b-chanina» «rabbi-chiyya» d c f) :
    test «rabbi-yose-b-chanina» «rabbi-chiyya» (¬d) c (¬f) ∧ ¬test «rabbi-yose-b-chanina» «rabbi-chiyya» (¬d) (¬c) f := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-chiyya»] at * <;> grind

end Talmud.DecayCarryingException
