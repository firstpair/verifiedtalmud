import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 29b:3-4. Moses fails to understand Rabbi Akiva’s lesson but is reassured by the appeal to Sinai.
MODEL: Test the inference that a law attributed to Moses must be immediately understood by him. Separate hearing that attribution from understanding the ongoing discussion.
-/
namespace Talmud.SinaiLessonRecognition
open Catalog

def test (v w : Person) (a u q : Prop) := v=«moses» ∧ w=«rabbi-akiva» ∧ (a ∧ ¬u ∧ (q → (a → u)))

theorem criterion (a u q : Prop) (h : test «moses» «rabbi-akiva» a u q) :
    ¬q ∧ ¬test «moses» «rabbi-akiva» a a q := by
  simp [test,«moses»,«rabbi-akiva»] at * <;> grind

theorem boundary (a u : Prop) :
    test «moses» «rabbi-akiva» a u False ↔ ¬u ∧ ¬(a → u) := by
  simp [test,«moses»,«rabbi-akiva»] at * <;> grind

end Talmud.SinaiLessonRecognition
