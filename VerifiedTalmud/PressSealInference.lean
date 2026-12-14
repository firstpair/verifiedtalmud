import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 20:5:3. The Sages’ agreement with Rabbi Meir on seals is invoked to classify the press.
MODEL: Compare the stated permissions for seals attached to land and to utensils on Sabbath and festival. Distinguish merely loosening from the more extensive operations.
-/
namespace Talmud.PressSealInference
open Catalog

def test (v : Person) (g s l : Prop) := v=«rabbi-meir» ∧ (¬g ∨ ¬s ∨ l)

theorem criterion (s l : Prop) :
    test «rabbi-meir» False s l ∧ ¬test «rabbi-meir» True s l ↔ s ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (g s l : Prop) (h : ¬test «rabbi-meir» g s l) :
    g ∧ test «rabbi-meir» g (¬s) l ∧ test «rabbi-meir» g s (¬l) := by
  simp [test] at * <;> grind

end Talmud.PressSealInference
