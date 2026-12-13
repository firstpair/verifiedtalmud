import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 24a:19-20. The Mishnah repeats Rabbi Meir’s retraction dispute for agreed adjudicators and an informal oath.
MODEL: Test whether proposed permissions in the two stated concessions can both be explained by a single side of this Mishnah. No conclusion about later limits on timing or the direction of payment.
-/
namespace Talmud.RetractionAcrossConcessions
open Catalog

def test (v : Person) (m j o : Prop) := v=«rabbi-meir» ∧ ((j ↔ m) ∧ (o ↔ m))

theorem criterion (j o : Prop) :
    test «rabbi-meir» True j o ∨ test «rabbi-meir» False j o ↔ (j ↔ o) := by
  simp [test] at * <;> grind

theorem boundary (m j o : Prop) (h : test «rabbi-meir» m j o) :
    test «rabbi-meir» (¬m) (¬j) (¬o) ∧ ¬test «rabbi-meir» (¬m) (¬j) o := by
  simp [test] at * <;> grind

end Talmud.RetractionAcrossConcessions
