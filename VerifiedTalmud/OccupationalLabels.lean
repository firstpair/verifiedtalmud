import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77a:11-12. Rav Yehuda construes the gatherer literally. A competing source says tanner and the discussion distinguishes scales of business.
MODEL: Hold the separate large-tanner category fixed. Compare combined coverage including either gatherers or small tanners.
-/
namespace Talmud.OccupationalLabels
open Catalog

def test (v : Person) (large small gathers literal : Prop) := v=«rav-yehudah-b-yechezkel» ∧ (large ∨ literal ∧ gathers ∨ ¬literal ∧ small)

theorem criterion (l s g : Prop) :
    (test «rav-yehudah-b-yechezkel» l s g True ↔ test «rav-yehudah-b-yechezkel» l s g False) ↔ (l ∨ (s ↔ g)) := by
  simp [test] at * <;> grind

theorem boundary (l s g : Prop) :
    test «rav-yehudah-b-yechezkel» l s g True ∧ test «rav-yehudah-b-yechezkel» l s g False ↔ l ∨ s ∧ g := by
  simp [test] at * <;> grind

end Talmud.OccupationalLabels
