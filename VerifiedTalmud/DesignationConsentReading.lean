import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 19a:7-9. Rabbi Yannai’s consent requirement is read in two ways and Rav Nahman bar Isaac maintains notice even under the earlier-money theory.
MODEL: Compare a restriction of the notice derivation to nonbetrothal money with its extension. Require adult maturity throughout. Model notice only without equating it with actual consent.
-/
namespace Talmud.DesignationConsentReading
open Catalog

def test (v w : Person) (a n m r : Prop) := v=«rabbi-yannai» ∧ w=«rav-nahman-b-yitzhak» ∧ (a ∧ ((¬m ∨ r) → n))

theorem criterion (a n m : Prop) :
    test «rabbi-yannai» «rav-nahman-b-yitzhak» a n m False ∧ ¬test «rabbi-yannai» «rav-nahman-b-yitzhak» a n m True ↔ a ∧ m ∧ ¬n := by
  simp [test,«rabbi-yannai»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a n : Prop) :
    test «rabbi-yannai» «rav-nahman-b-yitzhak» a n True True ↔ test «rabbi-yannai» «rav-nahman-b-yitzhak» a n True False ∧ test «rabbi-yannai» «rav-nahman-b-yitzhak» a n False False := by
  simp [test,«rabbi-yannai»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.DesignationConsentReading
