import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 68a:9-10. Rav Nahman bar Yitzhak answers the apparent conflict between Shmuel and an estate-based assessment.
MODEL: Allow the two support headings to cover food and clothing without dowry. If the estate rule reaches dowry too, both evaluations must coincide.
-/
namespace Talmud.SupportHeadings
open Catalog

def test (v w : Person) (d : Prop) (x y : Nat) := v=«shmuel-(amora)» ∧ w=«rav-nahman-b-yitzhak» ∧ (d → x=y)

theorem criterion (x y : Nat) :
    test «shmuel-(amora)» «rav-nahman-b-yitzhak» False x y ∧ ¬test «shmuel-(amora)» «rav-nahman-b-yitzhak» True x y ↔ x≠y := by
  simp [test,«shmuel-(amora)»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (d : Prop) (x y z : Nat) (h : test «shmuel-(amora)» «rav-nahman-b-yitzhak» d x y) (q : test «shmuel-(amora)» «rav-nahman-b-yitzhak» d x z) (k : y≠z) :
    ¬d ∧ test «shmuel-(amora)» «rav-nahman-b-yitzhak» d y z := by
  simp [test,«shmuel-(amora)»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.SupportHeadings
