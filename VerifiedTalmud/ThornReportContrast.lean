import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43b:9. The corrected report attributes Ulla’s reassurance to the lodged case and regards loose finds as routine.
MODEL: Let l mean lodged rather than loose, r the corrected version and c concern. Compare the initial speaker’s account with the correction without assigning a particular Rav Kahana identity.
-/
namespace Talmud.ThornReportContrast
open Catalog

def test (v : Person) (l r c : Prop) := v=«ulla» ∧ ((¬l → ¬c) ∧ (r → ¬c) ∧ (l ∧ ¬r → c))

theorem criterion (l c : Prop) :
    test «ulla» l True c ∧ test «ulla» l False c ↔ ¬l ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (l r : Prop) :
    test «ulla» l r True ∧ test «ulla» (¬l) r False ↔ l ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.ThornReportContrast
