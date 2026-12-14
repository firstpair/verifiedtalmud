import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 27b:18-20. The replies distinguish adoption of others’ wrongdoing and a missed opportunity to protest.
MODEL: Track grounds of personal involvement rather than a general doctrine of punishment.
-/
namespace Talmud.LiabilityThroughSilence
open Catalog

def test (a c p : Prop) := a ∨ c ∧ ¬p

theorem criterion (a c p : Prop) :
    test a c p ∧ ¬test a False p ↔ ¬a ∧ c ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a c p : Prop) :
    test a c p ∧ test a c True ↔ a := by
  simp [test] at * <;> grind

end Talmud.LiabilityThroughSilence
