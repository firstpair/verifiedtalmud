import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:10:8. Rabbi Ammi reports service in eight garments. Rabbi Yonah corrects the verb to consultation.
MODEL: Test evidence from this report for each activity only. Absence of evidence in a reading does not decide what else is permitted.
-/
namespace Talmud.EightGarmentTransmission
open Catalog

def test (v : Person) (service query : Prop) (garments : Nat) := garments=8 ∧ (v=«rabbi-ammi» ∧ service ∨ v=«rabbi-yonah» ∧ query)

theorem criterion (s q : Prop) (g : Nat) :
    test «rabbi-ammi» s q g ∧ ¬test «rabbi-yonah» s q g ↔ g=8 ∧ s ∧ ¬q := by
  simp [test,«rabbi-ammi»,«rabbi-yonah»] at * <;> grind

theorem boundary (s q : Prop) :
    (∀ g, test «rabbi-ammi» s q g ↔ test «rabbi-yonah» s q g) ↔ (s ↔ q) := by
  constructor
  · intro h
    simpa [test,«rabbi-ammi»,«rabbi-yonah»] using h 8
  · intro h g
    simp [test,«rabbi-ammi»,«rabbi-yonah»] <;> grind

end Talmud.EightGarmentTransmission
