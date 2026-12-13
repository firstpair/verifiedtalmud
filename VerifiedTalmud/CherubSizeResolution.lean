import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 13b:7. Rav Pappa presses a collapse of the cherub and human faces. Abaye distinguishes them by size.
MODEL: Compare distinguishability by kind alone with distinguishability by kind or size.
-/
namespace Talmud.CherubSizeResolution
open Catalog

def test (v : Person) (k s : Prop) := v=«rav-pappa» ∧ k ∨ v=«abaye» ∧ (k ∨ s)

theorem criterion (k s : Prop) :
    test «abaye» k s ∧ ¬test «rav-pappa» k s ↔ ¬k ∧ s := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

theorem boundary (k s : Prop) :
    (test «rav-pappa» k s ↔ test «abaye» k s) ↔ (s → k) := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

end Talmud.CherubSizeResolution
