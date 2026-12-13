import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 10a:6. Rav Yosef posits two places named Kedesh to reconcile a fortified city with a medium-sized refuge.
MODEL: Use the question’s assumption that the cited fortified city is large. Require the non-large condition on the refuge and relate the size predicates only when the referent is shared.
-/
namespace Talmud.KedeshReferentSplit
open Catalog

def test (v : Person) (s l r : Prop) := v=«rav-yosef-b-chiyya» ∧ (l ∧ ¬r ∧ (s → (l ↔ r)))

theorem criterion (s l r : Prop) (q : test «rav-yosef-b-chiyya» s l r) :
    ¬s ∧ ¬test «rav-yosef-b-chiyya» True l r := by
  simp [test] at * <;> grind

theorem boundary (s l r : Prop) (q : test «rav-yosef-b-chiyya» s l r) :
    ¬test «rav-yosef-b-chiyya» s r l ∧ (l ↔ ¬r) := by
  simp [test] at * <;> grind

end Talmud.KedeshReferentSplit
