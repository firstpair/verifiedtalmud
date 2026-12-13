import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 3:4:3. Three missing-person cases impose restrictions of both survival and death on the spouse’s access to teruma.
MODEL: Take the two examples as having opposite eligibility when marital status is known, under the ordinary assumptions implicit in the passage.
-/
namespace Talmud.DualTerumaUncertainty
open Catalog

def test (priest alive dead : Prop) := (alive → priest) ∧ (dead → ¬priest)

theorem criterion (a d : Prop) :
    ¬test True a d ∧ ¬test False a d ↔ a ∧ d := by
  simp [test] at * <;> grind

theorem boundary (a d : Prop) (h : a ∨ d) :
    (test True a d ↔ ¬test False a d) ↔ ¬(a ∧ d) := by
  simp [test] at * <;> grind

end Talmud.DualTerumaUncertainty
