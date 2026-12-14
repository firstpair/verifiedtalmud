import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 24a:9. Rabbi Meir’s grave-cover ruling challenges both purely precautionary explanations.
MODEL: Each explanation preserves Torah partition status. Assume the proposed bridge to grave-cover impurity and test the recorded contrary result.
-/
namespace Talmud.GraveCoverChallenge
open Catalog

def test (v : Person) (d f p i : Prop) := v=«rabbi-meir» ∧ (((d ∨ f) → p) ∧ (p → i))

theorem criterion (d f p i : Prop) (h : test «rabbi-meir» d f p i) (q : ¬i) :
    ¬d ∧ ¬f ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (d f i : Prop) :
    test «rabbi-meir» d f True i ∨ test «rabbi-meir» d f False i ↔ i ∨ (¬d ∧ ¬f) := by
  simp [test] at * <;> grind

end Talmud.GraveCoverChallenge
