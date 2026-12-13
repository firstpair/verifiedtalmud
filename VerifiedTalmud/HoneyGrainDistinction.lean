import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 36b:18. Rav Yehuda emphasizes honey in mixed porridge while Rav Yosef favors the grain blessing.
MODEL: Compare support for the grain blessing in plain and mixed cases. Use grain of the designated kinds as the premise for Rav Yosef’s argument, leaving non-grain dishes outside scope.
-/
namespace Talmud.HoneyGrainDistinction
open Catalog

def test (v : Person) (g m : Prop) := g ∧ (v=«rav-yehudah-b-yechezkel» ∧ ¬m ∨ v=«rav-yosef-b-chiyya»)

theorem criterion (g m : Prop) :
    test «rav-yosef-b-chiyya» g m ∧ ¬test «rav-yehudah-b-yechezkel» g m ↔ g ∧ m := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (g m : Prop) (q : test «rav-yosef-b-chiyya» g m) :
    test «rav-yehudah-b-yechezkel» g (¬m) ↔ ¬test «rav-yehudah-b-yechezkel» g m := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.HoneyGrainDistinction
