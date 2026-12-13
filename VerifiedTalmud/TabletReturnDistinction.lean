import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 87b:22. Alexandri counts the writing among three returns, while the tablets break and the letters fly away.
MODEL: Compare a reading requiring the carrier’s survival with a reading requiring only the writing’s return. Hold the two other returns fixed.
-/
namespace Talmud.TabletReturnDistinction
open Catalog

def test (v : Person) (requireCarrier intact writing : Prop) := v=«rabbi-alexandri» ∧ writing ∧ (requireCarrier → intact)

theorem criterion (i w : Prop) :
    test «rabbi-alexandri» False i w ∧ ¬test «rabbi-alexandri» True i w ↔ w ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) :
    test «rabbi-alexandri» r False True ↔ ¬r := by
  simp [test] at * <;> grind

end Talmud.TabletReturnDistinction
