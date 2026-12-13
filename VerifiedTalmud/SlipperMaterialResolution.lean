import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:1:9. Rav Hisda reconciles the slipper traditions by distinguishing cloth from leather.
MODEL: Assume mutually exclusive pure materials for each slipper and test a pair for joint eligibility.
-/
namespace Talmud.SlipperMaterialResolution
open Catalog

def test (v : Person) (x y : Prop) := v=«rav-chisda» ∧ (x ∧ y)

theorem criterion (x y : Prop) :
    ¬test «rav-chisda» x y ∧ ¬test «rav-chisda» (¬x) (¬y) ↔ (x ↔ ¬y) := by
  simp [test] at * <;> grind

theorem boundary (x y : Prop) :
    ¬test «rav-chisda» x y ∧ test «rav-chisda» True y ↔ ¬x ∧ y := by
  simp [test] at * <;> grind

end Talmud.SlipperMaterialResolution
