import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 1:1:7. Rabbi Isaac classifies the eating examples as primary tooth damage, followed by the oil anointing analogy.
MODEL: For the eating and oil cases alone, track bodily benefit, ordinary consumption and the oil analogue. Give consumption priority and distinguish derivative from primary coverage.
-/
namespace Talmud.ToothBenefitAnalogy
open Catalog

def test (v : Person) (b e a d : Prop) := v=«rabbi-yitzhak» ∧ (b ∧ (¬d ∧ e ∨ d ∧ ¬e ∧ a))

theorem criterion (b e a : Prop) :
    test «rabbi-yitzhak» b e a False ∨ test «rabbi-yitzhak» b e a True ↔ b ∧ (e ∨ a) := by
  simp [test] at * <;> grind

theorem boundary (b e a : Prop) (h : test «rabbi-yitzhak» b e a True) :
    test «rabbi-yitzhak» b True a False ∧ ¬test «rabbi-yitzhak» b True a True := by
  simp [test] at * <;> grind

end Talmud.ToothBenefitAnalogy
