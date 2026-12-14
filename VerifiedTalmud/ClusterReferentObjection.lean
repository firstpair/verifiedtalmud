import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 7a:13. Abaye challenges Rav Yosef’s inference from eating the egg cluster.
MODEL: The inference to the attached-egg view needs a report about eggs rather than the cluster itself. Model two candidate referents and require that attribution only under the proposed egg reference.
-/
namespace Talmud.ClusterReferentObjection
open Catalog

def test (v w : Person) (e c j : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«abaye» ∧ ((e ∨ c) ∧ (e → j))

theorem criterion (e c j : Prop) (h : test «rav-yosef-b-chiyya» «abaye» e c j) (p : ¬j) :
    c ∧ ¬e ∧ ¬test «rav-yosef-b-chiyya» «abaye» e False j := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (e c : Prop) :
    test «rav-yosef-b-chiyya» «abaye» e c True ∧ test «rav-yosef-b-chiyya» «abaye» e c False ↔ c ∧ ¬e := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ClusterReferentObjection
