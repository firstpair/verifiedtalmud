import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 8b:14. Rav challenges Rav Shmuel bar Shilat about a garden visit and receives an answer about continuing attention.
MODEL: Test the inference that absence implies neglect when continued attention remains possible. Compare a location-only test with one also requiring loss of attention. Track the account’s thirteen years as context, not a threshold.
-/
namespace Talmud.GardenDutyInference
open Catalog

def test (v w : Person) (g a : Prop) := v=«rav» ∧ w=«rabbi-shmuel-b-shilat» ∧ (g ∧ ¬a)

theorem criterion (g a : Prop) :
    (g ∧ ¬test «rav» «rabbi-shmuel-b-shilat» g a) ↔ g ∧ a := by
  simp [test,«rav»,«rabbi-shmuel-b-shilat»] at * <;> grind

theorem boundary (g a : Prop) :
    (test «rav» «rabbi-shmuel-b-shilat» g a ↔ test «rav» «rabbi-shmuel-b-shilat» False a) ↔ ¬g ∨ a := by
  simp [test,«rav»,«rabbi-shmuel-b-shilat»] at * <;> grind

end Talmud.GardenDutyInference
