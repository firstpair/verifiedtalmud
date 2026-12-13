import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 58b:9. Speech modeled on Job’s friends is forbidden toward a person suffering affliction, illness or bereavement.
MODEL: Track this specific rebuke and the three independent occasions named. No inference about blame or other forms of speech.
-/
namespace Talmud.JobSpeechScope
open Catalog

def test (v : Person) (a b c r : Prop) := v=«job-of-uz» ∧ (r ∧ (a ∨ b ∨ c))

theorem criterion (a b c r : Prop) :
    (test «job-of-uz» a b c r ∧ ¬test «job-of-uz» a False c r) ↔ b ∧ r ∧ ¬a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a b c r : Prop) :
    (test «job-of-uz» a b False r ∨ test «job-of-uz» False b c r) ↔ test «job-of-uz» a b c r := by
  simp [test] at * <;> grind

end Talmud.JobSpeechScope
