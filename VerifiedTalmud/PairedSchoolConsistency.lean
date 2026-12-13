import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:6:9. The baraita requires consistency across permissive and restrictive rulings before the heavenly voice and follows the House of Hillel afterward.
MODEL: Take two questions where the schools differ. Each flag records following the House of Hillel on that question.
-/
namespace Talmud.PairedSchoolConsistency
open Catalog

def test (later a b : Prop) := (a ∧ b) ∨ (¬later ∧ ¬a ∧ ¬b)

theorem criterion (a b : Prop) :
    test False a b ∧ ¬test True a b ↔ ¬a ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    ¬test False a b ↔ ((a ∨ b) ∧ ¬(a ∧ b)) := by
  simp [test] at * <;> grind

end Talmud.PairedSchoolConsistency
