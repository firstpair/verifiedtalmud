import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 31a:10-11. Rav Ashi uses a settled ruling before prayer. The adjacent teaching contrasts joy of a mitzva with unsuitable moods.
MODEL: Compare the reported practice with the separate mood test. Combining them is a stress test, without attributing the mood teaching to Rav Ashi.
-/
namespace Talmud.AshiPreparation
open Catalog

def test (v : Person) (settled joy distraction : Prop) (combined : Prop) := v=«rav-ashi» ∧ settled ∧ (combined → joy ∧ ¬distraction)

theorem criterion (s j d : Prop) :
    test «rav-ashi» s j d False ∧ ¬test «rav-ashi» s j d True ↔ s ∧ (¬j ∨ d) := by
  simp [test] at * <;> grind

theorem boundary (j d : Prop) :
    (∀ s : Prop, test «rav-ashi» s j d False ↔ test «rav-ashi» s j d True) ↔ j ∧ ¬d := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h s
    simp [test,h.1,h.2]

end Talmud.AshiPreparation
