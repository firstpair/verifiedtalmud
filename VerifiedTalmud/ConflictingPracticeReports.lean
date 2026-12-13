import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:4:2. Rabbi Shimon bar Carsana allows reliance on competing practice reports and Rabbi Mana prefers a reported collective ruling.
MODEL: Compare defensibility of following an individual report with the proposed override by a conflicting collective report.
-/
namespace Talmud.ConflictingPracticeReports
open Catalog

def test (v : Person) (i c r : Prop) := v=«rebbi-simeon-b-carsana» ∧ (i ∧ ¬(c ∧ r))

theorem criterion (i c : Prop) :
    test «rebbi-simeon-b-carsana» i c False ∧ ¬test «rebbi-simeon-b-carsana» i c True ↔ i ∧ c := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test «rebbi-simeon-b-carsana» i False r ∧ ¬test «rebbi-simeon-b-carsana» i True r ↔ i ∧ r := by
  simp [test] at * <;> grind

end Talmud.ConflictingPracticeReports
