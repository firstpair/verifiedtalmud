import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 32b:8-11. Yose the Galilean glosses elder by acquired wisdom. The continuation requires recognizable honor in an appropriate setting without monetary loss.
MODEL: Test the wisdom reading against an age-only alternative, holding the anonymous setting conditions common and treating visibility as genuine recognition.
-/
namespace Talmud.AcquiredWisdomAndHonor
open Catalog

def test (v : Person) (ageOnly old wise near suitable loss : Prop) := v=«rabbi-yose-hagelili» ∧ near ∧ suitable ∧ ¬loss ∧ (ageOnly ∧ old ∨ ¬ageOnly ∧ wise)

theorem criterion (o w n s l : Prop) :
    test «rabbi-yose-hagelili» False o w n s l ∧ ¬test «rabbi-yose-hagelili» True o w n s l ↔ ¬o ∧ w ∧ n ∧ s ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (o w n s l : Prop) :
    (test «rabbi-yose-hagelili» False o w n s l ↔ test «rabbi-yose-hagelili» True o w n s l) ↔ ¬n ∨ ¬s ∨ l ∨ (o ↔ w) := by
  simp [test] at * <;> grind

end Talmud.AcquiredWisdomAndHonor
