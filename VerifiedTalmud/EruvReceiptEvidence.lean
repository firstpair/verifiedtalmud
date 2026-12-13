import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 31b:17-20. Rav Hisda requires observed delivery while Rav Nahman limits reliance on an agent’s presumption.
MODEL: Separate seen delivery from receipt. Compare direct evidence of acceptance with presumed execution where allowed. The Torah restriction is used as a contrast, not a classification of this eruv.
-/
namespace Talmud.EruvReceiptEvidence
open Catalog

def test (v w : Person) (d a r t : Prop) := v=«rav-chisda» ∧ w=«rav-nachman-b-yaakov» ∧ (d ∧ (a ∨ r ∧ ¬t))

theorem criterion (d a r : Prop) :
    test «rav-chisda» «rav-nachman-b-yaakov» d a r False ∧ ¬test «rav-chisda» «rav-nachman-b-yaakov» d a r True ↔ d ∧ ¬a ∧ r := by
  simp [test,«rav-chisda»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (d a r t : Prop) (h : test «rav-chisda» «rav-nachman-b-yaakov» d a r t) :
    test «rav-chisda» «rav-nachman-b-yaakov» d True False True ∧ ¬test «rav-chisda» «rav-nachman-b-yaakov» False a r t := by
  simp [test,«rav-chisda»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.EruvReceiptEvidence
