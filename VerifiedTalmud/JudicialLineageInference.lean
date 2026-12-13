import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 76b:5-6. Rav Yosef links the court’s qualification with freedom from defects. The objection asks whether the source addresses physical defects alone.
MODEL: Test what can be inferred from service under either reading, without treating appearance as evidence of lineage.
-/
namespace Talmud.JudicialLineageInference
open Catalog

def test (v : Person) (serves physical lineage broad : Prop) := v=«rav-yosef-b-chiyya» ∧ (serves → physical ∧ (broad → lineage))

theorem criterion (s p l : Prop) :
    test «rav-yosef-b-chiyya» s p l False ∧ ¬test «rav-yosef-b-chiyya» s p l True ↔ s ∧ p ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (s p : Prop) :
    test «rav-yosef-b-chiyya» s p False False ∧ test «rav-yosef-b-chiyya» s p True False ↔ (s → p) := by
  simp [test] at * <;> grind

end Talmud.JudicialLineageInference
