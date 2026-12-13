import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 7a:10-12. Rav Huna bar Natan accepts the town list and transmits a reading about jealousy and silence. The reply to Rav Ashi’s parallel uses a grievance over food.
MODEL: Compare the trigger pairs alone. Only the first belongs to the reading Huna reports. Make no prediction of judgment.
-/
namespace Talmud.TownNameReadings
open Catalog

def test (v : Person) (parallel jealousy grievance silent : Prop) := v=«rav-huna-b-rav-natan» ∧ silent ∧ (parallel ∧ grievance ∨ ¬parallel ∧ jealousy)

theorem criterion (j g s : Prop) :
    test «rav-huna-b-rav-natan» False j g s ∧ ¬test «rav-huna-b-rav-natan» True j g s ↔ s ∧ j ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (j g s : Prop) :
    (test «rav-huna-b-rav-natan» False j g s ↔ test «rav-huna-b-rav-natan» True j g s) ↔ ¬s ∨ (j ↔ g) := by
  simp [test] at * <;> grind

end Talmud.TownNameReadings
