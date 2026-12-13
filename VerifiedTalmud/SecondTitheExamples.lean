import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:1:4. Rabbi Ishmael and Rabbi Akiva differ over how the examples restrict purchases with tithe money.
MODEL: Use earth-derived progeny versus the union of fruit, its offspring and its aids in the respective readings. These are textual classifications, including the disputed group, not biological judgments.
-/
namespace Talmud.SecondTitheExamples
open Catalog

def test (v : Person) (e f p a : Prop) := (v=«rabbi-yishmael-b-elisha» ∧ e) ∨ (v=«rabbi-akiva» ∧ (f ∨ p ∨ a))

theorem criterion (e f p a : Prop) :
    test «rabbi-akiva» e f p a ∧ ¬test «rabbi-yishmael-b-elisha» e f p a ↔ ¬e ∧ (f ∨ p ∨ a) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (e f p a : Prop) (h : test «rabbi-akiva» e f p a) :
    ¬test «rabbi-akiva» e f p False ↔ ¬f ∧ ¬p ∧ a := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.SecondTitheExamples
