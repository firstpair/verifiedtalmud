import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 63b:11-13. The passage explains why separate texts are needed for timing and blemish.
MODEL: Model only the two independent grounds of disqualification. No positive fitness conclusion from passing these two tests.
-/
namespace Talmud.ScapegoatIndependentBars
open Catalog

def test (t b x y : Prop) := (t ∧ x) ∨ (b ∧ y)

theorem criterion (x y : Prop) :
    test True True x y ∧ ¬test True False x y ↔ ¬x ∧ y := by
  simp [test] at * <;> grind

theorem boundary (x y : Prop) :
    (test True False x y ↔ test False True x y) ↔ (x ↔ y) := by
  simp [test] at * <;> grind

end Talmud.ScapegoatIndependentBars
