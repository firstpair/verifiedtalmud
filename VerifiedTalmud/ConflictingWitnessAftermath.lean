import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:3:2. Rabbi Yohanan cites different retrospective results for two against two on death and divorce.
MODEL: Hold the conflicting pairs fixed and compare remaining married after remarriage, with the contrary uniform rule as comparator.
-/
namespace Talmud.ConflictingWitnessAftermath
open Catalog

def test (v : Person) (d m : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (d ∧ m)

theorem criterion (d m : Prop) :
    m ∧ ¬test «rabbi-yochanan-b-napacha» d m ↔ m ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d m : Prop) (h : m) :
    (test «rabbi-yochanan-b-napacha» d m ↔ ¬test «rabbi-yochanan-b-napacha» (¬d) m) ∧ ¬test «rabbi-yochanan-b-napacha» d False := by
  simp [test] at * <;> grind

end Talmud.ConflictingWitnessAftermath
