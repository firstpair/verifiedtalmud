import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 40a:4. Rav Naḥman bar Yitzḥak locates the dispute in a joint formula. Rabbi Meir recognizes language of release in it.
MODEL: Assume all other betrothal requirements. Compare the two readings with a separate release already available as a control.
-/
namespace Talmud.DualDocumentReading
open Catalog

def test (v : Person) (explainer : Person) (prior joint broad : Prop) := v=«rabbi-meir» ∧ explainer=«rav-nahman-b-yitzhak» ∧ (prior ∨ joint ∧ broad)

theorem criterion (p j : Prop) :
    test «rabbi-meir» «rav-nahman-b-yitzhak» p j True ∧ ¬test «rabbi-meir» «rav-nahman-b-yitzhak» p j False ↔ ¬p ∧ j := by
  simp [test,«rabbi-meir»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (p j : Prop) :
    test «rabbi-meir» «rav-nahman-b-yitzhak» p j False ↔ test «rabbi-meir» «rav-nahman-b-yitzhak» p False True := by
  simp [test,«rabbi-meir»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.DualDocumentReading
