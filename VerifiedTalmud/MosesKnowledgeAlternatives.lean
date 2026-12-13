import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 60b:7. Rav Ḥanan bar Rava argues from Moses’ knowledge of the uncommon creature and his lack of field expertise.
MODEL: Test the inference conditional on an exhaustive list of sources of knowledge. An additional ordinary source is a hypothetical objection.
-/
namespace Talmud.MosesKnowledgeAlternatives
open Catalog

def test (v : Person) (knower : Person) (field other revelation : Prop) := v=«rav-hanan-b-rabbah» ∧ knower=«moses» ∧ (field ∨ other ∨ revelation)

theorem criterion (f o : Prop) :
    (∀ r : Prop, test «rav-hanan-b-rabbah» «moses» f o r → r) ↔ ¬f ∧ ¬o := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · simp [test] <;> grind

theorem boundary (o : Prop) :
    test «rav-hanan-b-rabbah» «moses» False o False ∧ test «rav-hanan-b-rabbah» «moses» False o True ↔ o := by
  simp [test,«rav-hanan-b-rabbah»,«moses»] at * <;> grind

end Talmud.MosesKnowledgeAlternatives
