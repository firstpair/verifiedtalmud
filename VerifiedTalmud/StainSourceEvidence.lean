import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 59a:9. Rava distinguishes finding a source stain from mere handling of a colored object.
MODEL: Compare the reported permission for different colors with the objection from handling red when black is found. Test whether a match is required under each route.
-/
namespace Talmud.StainSourceEvidence
open Catalog

def test (v : Person) (f m : Prop) := v=«rava» ∧ (f ∨ m)

theorem criterion (m : Prop) :
    test «rava» True m ∧ ¬test «rava» False m ↔ ¬m := by
  simp [test] at * <;> grind

theorem boundary (f a b : Prop) :
    test «rava» f a ∧ test «rava» f b ∧ ¬(a ∧ b) ↔ f ∧ ¬(a ∧ b) := by
  simp [test] at * <;> grind

end Talmud.StainSourceEvidence
