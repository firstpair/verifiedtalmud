import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 52a:8. The Sages rebut a reported judicial precedent by questioning the earlier court’s proficiency. Elazar ben Tzadok’s namesakes remain unresolved.
MODEL: Test whether observed practice entails a rule assuming proficient courts always conform. No converse from conformity to proficiency.
-/
namespace Talmud.ProficiencyPrecedent
open Catalog

def test (proficient observed valid : Prop) := proficient → (observed ↔ valid)

theorem criterion (p o : Prop) :
    (∀ v : Prop, test p o v → v) ↔ p ∧ o := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · simp [test] <;> grind

theorem boundary (p : Prop) :
    test p True True ∧ test p True False ↔ ¬p := by
  simp [test] at * <;> grind

end Talmud.ProficiencyPrecedent
