import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121a:5-6. The attempted inference to Rabbi Yehuda ben Bava’s leniency has a water exception.
MODEL: For the disputed late identification model the two defenses as the lenient reading or the water case without a wound and with immediate inspection.
-/
namespace Talmud.WaterPreservationAlternative
open Catalog

def test (v : Person) (l i w : Prop) := v=«rabbi-yehudah-b-bava» ∧ (l ∨ (i ∧ ¬w))

theorem criterion (l i w : Prop) (h : test «rabbi-yehudah-b-bava» l i w) :
    (¬l → i ∧ ¬w) ∧ ((w ∨ ¬i) → l) := by
  simp [test] at * <;> grind

theorem boundary (i w : Prop) :
    test «rabbi-yehudah-b-bava» True i w ∧ test «rabbi-yehudah-b-bava» False i w ↔ i ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.WaterPreservationAlternative
