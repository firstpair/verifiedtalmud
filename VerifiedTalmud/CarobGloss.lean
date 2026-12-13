import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 155a:10-11. The objection reads Rabbi Yehuda’s daka as small livestock. The reply instead takes the expression to denote large stock particular about food.
MODEL: Compare which animals the phrase would single out, not general permission under either reading.
-/
namespace Talmud.CarobGloss
open Catalog

def test (v : Person) (literal small choosy : Prop) := v=«rabbi-yehudah-b-ilai» ∧ ((literal ∧ small) ∨ (¬literal ∧ ¬small ∧ choosy))

theorem exclusive (s c : Prop) :
    ¬(test «rabbi-yehudah-b-ilai» True s c ∧ test «rabbi-yehudah-b-ilai» False s c) := by
  simp [test] at * <;> grind

theorem agreement (s c : Prop) :
    (test «rabbi-yehudah-b-ilai» True s c ↔ test «rabbi-yehudah-b-ilai» False s c) ↔ ¬s ∧ ¬c := by
  simp [test] at * <;> grind

end Talmud.CarobGloss
