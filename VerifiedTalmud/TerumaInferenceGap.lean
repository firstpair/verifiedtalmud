import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:2:7. Samuel bar Rav Isaac asks whether the restriction forces Rabbi Eliezer’s degree-transfer theory. The answer gives an independent precaution.
MODEL: Consider closure under these two grounds alone. No broader purity classification is assumed.
-/
namespace Talmud.TerumaInferenceGap
open Catalog

def test (v : Person) (transfer precaution restricted : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ (restricted ↔ transfer ∨ precaution)

theorem criterion (t p r : Prop) (h : test «rabbi-shmuel-b-yitzhak» t p r) :
    r ∧ ¬t ↔ p ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (p r : Prop) :
    test «rabbi-shmuel-b-yitzhak» True p r ∧ test «rabbi-shmuel-b-yitzhak» False p r ↔ p ∧ r := by
  simp [test] at * <;> grind

end Talmud.TerumaInferenceGap
