import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 53b:13-15. Rabbi Meir and Rabbi Yehuda reverse the accidental planting exception between Sabbath and the sabbatical year.
MODEL: Select one of the two settings with Sabbath as the positive flag. The result tracks permission to keep the planting.
-/
namespace Talmud.CrossedPlantingRulings
open Catalog

def test (v : Person) (s a : Prop) := a ∧ (v=«rabbi-meir» ∧ s ∨ v=«rabbi-yehudah-b-ilai» ∧ ¬s)

theorem criterion (s a : Prop) :
    (test «rabbi-meir» s a ↔ test «rabbi-yehudah-b-ilai» s a) ↔ ¬a := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (s a : Prop) :
    (test «rabbi-meir» s a ↔ test «rabbi-yehudah-b-ilai» (¬s) a) ∧ ¬(test «rabbi-meir» s a ∧ test «rabbi-yehudah-b-ilai» s a) := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.CrossedPlantingRulings
