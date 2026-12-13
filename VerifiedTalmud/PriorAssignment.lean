import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 12b:2-4. Rava separates prior assignment from retrospective validity and attributes the intent rule to Rabbi Natan.
MODEL: Compare the competence bar before assignment with lack of intent after supervised proper performance. Assume competence suffices for effective intent, no other defect.
-/
namespace Talmud.PriorAssignment
open Catalog

def test (v : Person) (competent observed correct : Prop) := (v=«rava» ∧ competent) ∨ (v=«rabbi-natan-habavli» ∧ (competent ∨ observed) ∧ correct)

theorem criterion (c x y : Prop) :
    (test «rabbi-natan-habavli» c x y ∧ ¬test «rava» c x y) ↔ ¬c ∧ x ∧ y := by
  simp [test,«rava»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (c x y : Prop) :
    (test «rabbi-natan-habavli» c x y ∧ ¬test «rabbi-natan-habavli» c False y) ↔ (test «rabbi-natan-habavli» c x y ∧ ¬test «rava» c x y) := by
  simp [test,«rava»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.PriorAssignment
