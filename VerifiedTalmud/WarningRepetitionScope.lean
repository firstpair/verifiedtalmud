import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 3a:16-19. Rabbi Yishmael treats the repetition as narrative while Rabbi Akiva reads a further obligation.
MODEL: Limit the readings to the warning verse. Distinguish explicit permission from whether omission is permitted, and mark whether repetition carries independent force.
-/
namespace Talmud.WarningRepetitionScope
open Catalog

def test (v : Person) (r i a : Prop) := i ∧ (v=«rabbi-yishmael-b-elisha» ∧ ¬r ∧ a ∨ v=«rabbi-akiva» ∧ r ∧ ¬a)

theorem criterion (r i a : Prop) (h : test «rabbi-yishmael-b-elisha» r i a ∨ test «rabbi-akiva» r i a) :
    i ∧ (a ↔ ¬r) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (r i a : Prop) (h : test «rabbi-yishmael-b-elisha» r i a) :
    test «rabbi-akiva» (¬r) i (¬a) ∧ ¬test «rabbi-akiva» (¬r) i a := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.WarningRepetitionScope
