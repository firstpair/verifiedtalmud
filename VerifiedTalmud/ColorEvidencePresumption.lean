import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 56b:7. Rav Ashi draws a general testing requirement after Rav Nahman bar Yitzhak’s newly revealed defect and the Gemara resists presuming a defect.
MODEL: Model only initially normal cases. Let u mark the proposed universal requirement, t availability of later evidence and g a newly revealed change. Compare grounds to withhold approval as argued, not practical guidance.
-/
namespace Talmud.ColorEvidencePresumption
open Catalog

def test (v w : Person) (u t g : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rav-ashi» ∧ ((t ∧ g) ∨ (u ∧ ¬t))

theorem criterion (t g : Prop) :
    test «rav-nahman-b-yitzhak» «rav-ashi» True t g ∧ ¬test «rav-nahman-b-yitzhak» «rav-ashi» False t g ↔ ¬t := by
  simp [test,«rav-nahman-b-yitzhak»,«rav-ashi»] at * <;> grind

theorem boundary (u g : Prop) :
    test «rav-nahman-b-yitzhak» «rav-ashi» u True g ∧ ¬test «rav-nahman-b-yitzhak» «rav-ashi» u False g ↔ g ∧ ¬u := by
  simp [test,«rav-nahman-b-yitzhak»,«rav-ashi»] at * <;> grind

end Talmud.ColorEvidencePresumption
