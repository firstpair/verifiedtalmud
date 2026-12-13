import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:1:17. Rabbi Yishmael’s argument as reported by Rabbi Yohanan encounters a distinction concerning benefit.
MODEL: Compare two dimensions of severity. The passage’s outsider language is taken only as a premise of the argument.
-/
namespace Talmud.OrlahSeverityObjection
open Catalog

def test (v : Person) (a u b : Prop) := v=«rabbi-yishmael-b-elisha» ∧ (a ∧ (u → b))

theorem criterion (a u b : Prop) :
    a ∧ ¬test «rabbi-yishmael-b-elisha» a u b ↔ a ∧ u ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a u : Prop) :
    (test «rabbi-yishmael-b-elisha» a u True ↔ test «rabbi-yishmael-b-elisha» a u False) ↔ ¬a ∨ ¬u := by
  simp [test] at * <;> grind

end Talmud.OrlahSeverityObjection
