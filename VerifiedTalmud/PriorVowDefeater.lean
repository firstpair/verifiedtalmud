import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 30b:16-18. The proposed inference from birds to consecrated animals encounters both a textual exclusion and an ownership objection.
MODEL: Track proposed disqualification under the analogy, the verse and the property objection independently.
-/
namespace Talmud.PriorVowDefeater
open Catalog

def test (a e o : Prop) := a ∧ ¬e ∧ o

theorem criterion (a e o : Prop) :
    ¬test a e o ∧ test a False o ↔ a ∧ e ∧ o := by
  simp [test] at * <;> grind

theorem boundary (a e o : Prop) :
    ¬test a False o ∧ ¬test a e True ∧ test a False True ↔ a ∧ e ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.PriorVowDefeater
