import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:1:4-5. Rabbi Abbahu transmits Rabbi Eleazar’s extension of a prohibition of eating to benefit absent an exception.
MODEL: For the stated examples allow express alternative use e or the analogy to water a to defeat this inference. The test concerns the inferred ban alone.
-/
namespace Talmud.BenefitExceptionGrounds
open Catalog

def test (v w : Person) (e a : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-elazar-b-pedat» ∧ (¬e ∧ ¬a)

theorem criterion (e a : Prop) :
    test «rabbi-abahu» «rabbi-elazar-b-pedat» False a ∧ ¬test «rabbi-abahu» «rabbi-elazar-b-pedat» e a ↔ e ∧ ¬a := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (e a : Prop) (_q : ¬test «rabbi-abahu» «rabbi-elazar-b-pedat» e a) :
    ¬test «rabbi-abahu» «rabbi-elazar-b-pedat» False a ∧ ¬test «rabbi-abahu» «rabbi-elazar-b-pedat» e False ↔ e ∧ a := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.BenefitExceptionGrounds
