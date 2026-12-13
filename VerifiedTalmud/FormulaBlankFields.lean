import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 3:2:2. Rabbi Yirmeya transmits Zeira’s contrast between intention for the names and for the general form. Validity is inferred from the converse invalid case.
MODEL: Test the inference under the extra premise that the general wording is immaterial once the names are properly intended. Hold date and remaining conditions fixed.
-/
namespace Talmud.FormulaBlankFields
open Catalog

def test (v : Person) (teacher : Person) (names form incidental : Prop) := v=«rabbi-yirmeyah» ∧ teacher=«rav-zera» ∧ names ∧ (form ∨ incidental)

theorem criterion (i : Prop) :
    ¬test «rabbi-yirmeyah» «rav-zera» False True i ∧ test «rabbi-yirmeyah» «rav-zera» True False i ↔ i := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

theorem boundary (n : Prop) :
    test «rabbi-yirmeyah» «rav-zera» n True True ∧ test «rabbi-yirmeyah» «rav-zera» n True False ↔ n := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

end Talmud.FormulaBlankFields
