import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 99b:17-18. Rav Yosef proposes denying public benefit from scholars as an example and Abaye objects that it also counts as misreading Torah.
MODEL: Distinguish the epikoros and misinterpretation labels. Test the proposed example against both classifications without assuming disjointness.
-/
namespace Talmud.ScholarBenefitDenial
open Catalog

def test (v : Person) (d e p : Prop) := v=«rav-yosef-b-chiyya» ∧ (d → e) ∨ v=«abaye» ∧ (d → p)

theorem criterion (d e p : Prop) (h : test «rav-yosef-b-chiyya» d e p) (q : test «abaye» d e p) :
    (¬(e ∧ p) → ¬d) ∧ (d → (e ↔ p)) := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (d e : Prop) :
    test «rav-yosef-b-chiyya» d e False ∧ ¬test «abaye» d e False ↔ d ∧ e := by
  simp [test,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ScholarBenefitDenial
