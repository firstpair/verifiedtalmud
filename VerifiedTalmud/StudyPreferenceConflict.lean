import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 19a:5-6. Levi requests Proverbs and Rabbi Shimon son of Rabbi requests Psalms before the lesson on choice.
MODEL: Represent a shared session as covering one or both requested works. Satisfaction means only that a stated request was met.
-/
namespace Talmud.StudyPreferenceConflict
open Catalog

def test (v : Person) (p s : Prop) := v=«levi-b-sisi» ∧ p ∨ v=«rabbi-shimon-b-rabbi» ∧ s

theorem criterion (p s : Prop) (q : p ∨ s) :
    (test «levi-b-sisi» p s ↔ test «rabbi-shimon-b-rabbi» p s) ↔ p ∧ s := by
  simp [test,«levi-b-sisi»,«rabbi-shimon-b-rabbi»] at * <;> grind

theorem boundary (p s : Prop) (h : test «rabbi-shimon-b-rabbi» p s) (q : ¬test «levi-b-sisi» p s) :
    test «levi-b-sisi» s p ∧ ¬test «rabbi-shimon-b-rabbi» s p ∧ test «levi-b-sisi» True s ∧ test «rabbi-shimon-b-rabbi» True s := by
  simp [test,«levi-b-sisi»,«rabbi-shimon-b-rabbi»] at * <;> grind

end Talmud.StudyPreferenceConflict
