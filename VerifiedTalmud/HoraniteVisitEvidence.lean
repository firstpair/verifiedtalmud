import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 13b:12. The schools dispute the evidentiary force of the visit to Rabbi Yohanan with his table indoors.
MODEL: Let o denote seeing the practice, r the reported rebuke and a acquiescence. Under the argument from unchallenged observation infer acquiescence only from an observed practice without rebuke. A rebuke excludes it.
-/
namespace Talmud.HoraniteVisitEvidence
open Catalog

def test (v : Person) (o r a : Prop) := v=«rabbi-yochanan-hachorani» ∧ ((o ∧ ¬r → a) ∧ (r → ¬a))

theorem criterion (r o : Prop) (s : o) :
    (test «rabbi-yochanan-hachorani» o r True ↔ ¬r) ∧ (test «rabbi-yochanan-hachorani» o r False ↔ r) := by
  simp [test] at * <;> grind

theorem boundary (r o : Prop) :
    (test «rabbi-yochanan-hachorani» o r True ∧ test «rabbi-yochanan-hachorani» o r False) ↔ ¬o ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.HoraniteVisitEvidence
