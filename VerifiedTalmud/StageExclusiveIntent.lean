import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 63a:5-6. Abaye explains the contrast using separate stages, followed by Rabbi Meir’s half-act principle.
MODEL: Restrict to two stages. A mixed stage does not count as exclusively improper. Compare partial and full thresholds.
-/
namespace Talmud.StageExclusiveIntent
open Catalog

def test (v : Person) (first second : Prop) := (first ∧ second) ∨ (v=«rabbi-meir» ∧ (first ∨ second))

theorem witness (a b : Prop) :
    test «rabbi-meir» a b ∧ ¬(a ∧ b) ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

theorem order (a b : Prop) :
    (test «rabbi-meir» a b ↔ test «rabbi-meir» b a) ∧ (test «rabbi-meir» a False ↔ a) := by
  simp [test] at * <;> grind

end Talmud.StageExclusiveIntent
