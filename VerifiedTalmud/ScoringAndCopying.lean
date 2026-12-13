import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 18b:16-17. Abaye’s permission to write without an exemplar is compared with a baraita and a conclusion distinguishing scoring.
MODEL: Assume proficiency as in the passage. Flags m and s indicate mezuzah rather than tefillin, and scoring. Compare the conclusion f with the cited baraita concerning a scribe writing from memory, without attributing the scoring distinction to Abaye.
-/
namespace Talmud.ScoringAndCopying
open Catalog

def test (v : Person) (m s f : Prop) := v=«abaye» ∧ ((f ∧ m → s))

theorem criterion (m s : Prop) :
    test «abaye» m s False ∧ ¬test «abaye» m s True ↔ m ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (s f : Prop) :
    (test «abaye» True s f ↔ test «abaye» False s f) ↔ ¬f ∨ s := by
  simp [test] at * <;> grind

end Talmud.ScoringAndCopying
