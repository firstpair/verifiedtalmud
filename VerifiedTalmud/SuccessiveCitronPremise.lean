import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 137a:14-15. Rav Nahman bar Hisda extends a dispute over usufruct to the first recipient’s citron, but Rav Nahman bar Yitzhak questions that transfer.
MODEL: Compare making ownership depend on the disputed equivalence with allowing an independent basis for possession. The objection continues on the next side, so the second branch is a test of the inference, not its final resolution.
-/
namespace Talmud.SuccessiveCitronPremise
open Catalog

def test (v : Person) (u b : Prop) := v=«rav-nahman-b-hisda» ∧ u ∨ v=«rav-nahman-b-yitzhak» ∧ (b ∨ u)

theorem criterion (u b : Prop) :
    test «rav-nahman-b-yitzhak» u b ∧ ¬test «rav-nahman-b-hisda» u b ↔ b ∧ ¬u := by
  simp [test,«rav-nahman-b-hisda»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (b : Prop) :
    (test «rav-nahman-b-yitzhak» True b ↔ test «rav-nahman-b-yitzhak» False b) ↔ b := by
  simp [test,«rav-nahman-b-hisda»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.SuccessiveCitronPremise
