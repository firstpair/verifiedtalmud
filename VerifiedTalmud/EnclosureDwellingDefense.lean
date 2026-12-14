import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:6:2. Rabbi Mana reconciles Rabbi Yehuda’s proximity rule with dwelling status.
MODEL: Compare an exception permitting a dwelling equivalent to qualify independently of proximity with a reading requiring proximity in all cases. Keep the grounds for dwelling status as a premise.
-/
namespace Talmud.EnclosureDwellingDefense
open Catalog

def test (v : Person) (p d : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (p ∨ d)

theorem criterion (p d : Prop) :
    test «rabbi-yehudah-b-ilai» p d ∧ ¬p ↔ ¬p ∧ d := by
  simp [test] at * <;> grind

theorem boundary (p d : Prop) :
    (test «rabbi-yehudah-b-ilai» p d ↔ test «rabbi-yehudah-b-ilai» (¬p) d) ↔ d := by
  simp [test] at * <;> grind

end Talmud.EnclosureDwellingDefense
