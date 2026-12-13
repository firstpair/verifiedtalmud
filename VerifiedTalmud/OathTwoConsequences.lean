import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 3b:9. Rabbi Yishmael’s future restriction distinguishes an inadvertent offering from the intentional case.
MODEL: Track whether a violation is prospective and deliberate. Compare presence of a consequence on either branch, not their interchangeability.
-/
namespace Talmud.OathTwoConsequences
open Catalog

def test (v : Person) (f d : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (d ∨ (¬d ∧ f))

theorem criterion (f d : Prop) :
    test «rabbi-yishmael-b-elisha» f d ∧ ¬test «rabbi-yishmael-b-elisha» f (¬d) ↔ d ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) :
    test «rabbi-yishmael-b-elisha» f True ∧ test «rabbi-yishmael-b-elisha» f False ↔ f := by
  simp [test] at * <;> grind

end Talmud.OathTwoConsequences
