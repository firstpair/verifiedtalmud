import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 13a:14-17. Rava reconciles Rabbi Akiva’s stage distinction with the Mishnah by separating two kinds of intent.
MODEL: Mark sprinkling as opposed to collection and out-of-time intent as opposed to wrong designation. Focus on cases where wrong designation disqualifies. Test a defect at the stage, without asserting final piggul liability.
-/
namespace Talmud.CollectionIntentClasses
open Catalog

def test (v w : Person) (s t : Prop) := v=«rava» ∧ w=«rabbi-akiva» ∧ (¬t ∨ s)

theorem criterion (t : Prop) :
    test «rava» «rabbi-akiva» True t ∧ ¬test «rava» «rabbi-akiva» False t ↔ t := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> grind

theorem boundary (s : Prop) :
    test «rava» «rabbi-akiva» s False ∧ ¬test «rava» «rabbi-akiva» s True ↔ ¬s := by
  simp [test,«rava»,«rabbi-akiva»] at * <;> grind

end Talmud.CollectionIntentClasses
