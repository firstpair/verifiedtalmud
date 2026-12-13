import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 35b:10-12. Rav Nahman bar Yitzhak defends three recitations with lexical parallels.
MODEL: Test joint support for mashirin, mashhirin and manshirin by the cited hair and scissors examples and either the wet garments or gleanings example. This is support, not determination of a preferred reading.
-/
namespace Talmud.VariantLexicalSupport
open Catalog

def test (v : Person) (h s g l : Prop) := v=«rav-nahman-b-yitzhak» ∧ (h ∧ s ∧ (g ∨ l))

theorem criterion (h s g l : Prop) :
    test «rav-nahman-b-yitzhak» h s g l ∧ ¬test «rav-nahman-b-yitzhak» h s False l ↔ h ∧ s ∧ g ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (h s g l : Prop) :
    test «rav-nahman-b-yitzhak» h s False l ∧ test «rav-nahman-b-yitzhak» h s g False ↔ h ∧ s ∧ g ∧ l := by
  simp [test] at * <;> grind

end Talmud.VariantLexicalSupport
