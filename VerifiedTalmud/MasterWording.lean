import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 45a:6-8. Rabbi Yoshiya challenges the father reading on the word master. His proposed sale abroad is challenged in turn on the direction of escape.
MODEL: Test these two textual requirements cumulatively, without ruling on another baraita.
-/
namespace Talmud.MasterWording
open Catalog

def test (v : Person) (master : Prop) := v=«rabbi-yoshiah» ∧ master

theorem survivor (m i : Prop) :
    ((test «rabbi-yoshiah» m ∧ i) ∨ (test «rabbi-yoshiah» m ∧ ¬i)) ↔ test «rabbi-yoshiah» m := by
  simp [test] at * <;> grind

theorem objection (m i : Prop) :
    (test «rabbi-yoshiah» m ∧ ¬(m ∧ i)) ↔ m ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.MasterWording
