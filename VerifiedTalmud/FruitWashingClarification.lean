import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 106a:14. Rava rejects the inference from cleanliness to positive religious status.
MODEL: Contrast the suggested optional mitzva with mere permission by testing obligation and mitzva separately.
-/
namespace Talmud.FruitWashingClarification
open Catalog

def test (v : Person) (o m : Prop) := v=«rava» ∧ (¬o ∧ ¬m)

theorem criterion (o m : Prop) :
    ¬o ∧ ¬test «rava» o m ↔ ¬o ∧ m := by
  simp [test] at * <;> grind

theorem boundary (o m : Prop) :
    ¬test «rava» o m ∧ test «rava» False m ↔ o ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.FruitWashingClarification
