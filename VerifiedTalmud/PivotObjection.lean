import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 94b:3-4. Rav Aḥa bar Yaakov suggests a pivot in answer to the argument from unchanged stellar positions.
MODEL: Test the countermodel as logic alone. Assume observable displacement iff rotation occurs off a fixed pivot.
-/
namespace Talmud.PivotObjection
open Catalog

def test (v : Person) (moving pivot shifted : Prop) := v=«rav-aha-b-yaakov» ∧ (shifted ↔ moving ∧ ¬pivot)

theorem elimination (m p : Prop) (h : test «rav-aha-b-yaakov» m p False) :
    ¬p → ¬m := by
  simp [test] at * <;> grind

theorem ambiguity (p : Prop) :
    test «rav-aha-b-yaakov» True p False ∧ test «rav-aha-b-yaakov» False p False ↔ p := by
  simp [test] at * <;> grind

end Talmud.PivotObjection
