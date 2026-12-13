import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 19b:10-13. Rabbi Akiva’s contrasting retraction reports are reconciled by fear and timing of the offering.
MODEL: Test only whether retraction remains effective. For a fearful response before the offering premature erasure is expressly insufficient. Treat a firm refusal as effective at either stage.
-/
namespace Talmud.RetractionStageTest
open Catalog

def test (v : Person) (f o : Prop) := v=«rabbi-akiva» ∧ ((f → ¬o))

theorem criterion (f o : Prop) :
    test «rabbi-akiva» f o ∧ ¬test «rabbi-akiva» f (¬o) ↔ f ∧ ¬o := by
  simp [test] at * <;> grind

theorem boundary (f o : Prop) :
    test «rabbi-akiva» f o ∧ test «rabbi-akiva» (¬f) o ↔ ¬o := by
  simp [test] at * <;> grind

end Talmud.RetractionStageTest
