import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 84a:15. Rabbi Akiva emphasizes matching verb forms. Rabbi Yishmael emphasizes matching legal status.
MODEL: Compare the two initial criteria before Rabbi Akiva’s answer reclassifying the status.
-/
namespace Talmud.AnalogyPriorities
open Catalog

def test (v : Person) (word status : Prop) := (v=«rabbi-akiva» ∧ word) ∨ (v=«rabbi-yishmael-b-elisha» ∧ status)

theorem split (w s : Prop) :
    (test «rabbi-akiva» w s ↔ ¬test «rabbi-yishmael-b-elisha» w s) ↔ ¬(w ↔ s) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem revision (w s : Prop) (h : test «rabbi-akiva» w s) :
    test «rabbi-akiva» w True ∧ test «rabbi-yishmael-b-elisha» w True := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.AnalogyPriorities
