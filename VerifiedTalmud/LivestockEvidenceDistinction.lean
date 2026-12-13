import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 40a:7. Rabbi Yishmael infers the paired condition from two sacs. Rabbi Akiva substitutes examination.
MODEL: Fix the disputed livestock setting. Treat the two indications as independent for testing the inference, not as a claim about biology.
-/
namespace Talmud.LivestockEvidenceDistinction
open Catalog

def test (v : Person) (s e : Prop) := v=«rabbi-yishmael-b-elisha» ∧ s ∨ v=«rabbi-akiva» ∧ e

theorem criterion (s e : Prop) :
    (test «rabbi-yishmael-b-elisha» s e ↔ test «rabbi-akiva» s e) ↔ (s ↔ e) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (s e : Prop) :
    ¬(test «rabbi-yishmael-b-elisha» s e ↔ test «rabbi-akiva» s e) ↔ (test «rabbi-yishmael-b-elisha» s e ↔ test «rabbi-akiva» s (¬e)) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.LivestockEvidenceDistinction
