import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48b:20. Rabbi Elazar and Rava take smallness as a failure of faith or as a reference to children.
MODEL: Compare referents only. Let f denote deficient trust, c childhood and p the stated parentage. No moral equivalence or actual judgment is inferred.
-/
namespace Talmud.SmallnessReadings
open Catalog

def test (v : Person) (f c p : Prop) := v=«rabbi-elazar-b-pedat» ∧ f ∨ v=«rava» ∧ c ∧ p

theorem criterion (f c p : Prop) :
    test «rabbi-elazar-b-pedat» f c p ∧ ¬test «rava» f c p ↔ f ∧ (¬c ∨ ¬p) := by
  simp [test,«rabbi-elazar-b-pedat»,«rava»] at * <;> grind

theorem boundary (f c : Prop) :
    (test «rabbi-elazar-b-pedat» f c True ↔ test «rabbi-elazar-b-pedat» f c False) ∧ (¬(test «rava» f c True ↔ test «rava» f c False) ↔ c) := by
  simp [test,«rabbi-elazar-b-pedat»,«rava»] at * <;> grind

end Talmud.SmallnessReadings
