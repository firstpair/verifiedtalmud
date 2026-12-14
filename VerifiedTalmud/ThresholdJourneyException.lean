import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 94b:8-9. Abaye distinguishes readiness from the distant location in Rabbi Eliezer’s threshold rule.
MODEL: Compare the bare threshold criterion with its application only to one otherwise fit. No inference of actual liability from failure of this exemption.
-/
namespace Talmud.ThresholdJourneyException
open Catalog

def test (v : Person) (d f : Prop) := d ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ v=«abaye» ∧ f)

theorem criterion (d f : Prop) :
    test «rabbi-eliezer-b-hyrcanus» d f ∧ ¬test «abaye» d f ↔ d ∧ ¬f := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«abaye»] at * <;> grind

theorem boundary (d f : Prop) :
    (test «abaye» d f ↔ test «abaye» (¬d) f) ↔ ¬f := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«abaye»] at * <;> grind

end Talmud.ThresholdJourneyException
