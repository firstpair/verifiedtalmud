import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 4:7:2-3. The false report and annulled vow arguments both rely on advance knowledge of a bar to return.
MODEL: Test the stated rationale under an explicit assumption that advance knowledge removes the initial reservation. Track each failed ground separately.
-/
namespace Talmud.DivorceFinalityParallel
open Catalog

def test (k r f a : Prop) := ¬k ∧ r ∧ (f ∨ a)

theorem criterion (k r f a : Prop) :
    test k r f a ↔ test k r f False ∨ test k r False a := by
  simp [test] at * <;> grind

theorem boundary (r f a : Prop) :
    test False r f a ∧ ¬test True r f a ↔ r ∧ (f ∨ a) := by
  simp [test] at * <;> grind

end Talmud.DivorceFinalityParallel
