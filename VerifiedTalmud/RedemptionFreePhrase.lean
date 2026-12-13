import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 32a:9-16. Rav Nahman bar Yitzhak requires an available term for the analogy and the discussion tests competing derivations.
MODEL: Treat the tithe and firstborn challenges to deriving dedications as independent failures. The extra passage expression is a separate route freeing the tithe clause. Model availability, not the full law of redemption.
-/
namespace Talmud.RedemptionFreePhrase
open Catalog

def test (v : Person) (a b t : Prop) := v=«rav-nahman-b-yitzhak» ∧ (¬a ∨ ¬b ∨ t)

theorem criterion (a b : Prop) :
    test «rav-nahman-b-yitzhak» a b True ∧ ¬test «rav-nahman-b-yitzhak» a b False ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b t : Prop) (q : ¬test «rav-nahman-b-yitzhak» a b t) :
    test «rav-nahman-b-yitzhak» False b t ∧ test «rav-nahman-b-yitzhak» a False t ∧ ¬t := by
  simp [test] at * <;> grind

end Talmud.RedemptionFreePhrase
