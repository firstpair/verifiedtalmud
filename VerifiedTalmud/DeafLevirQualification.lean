import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:4:3. Rabbi Abba Mari and Rabbi Mattaniah offer two possible restrictions reconciling the disabling case with permission to eat.
MODEL: Use disability apart from deafness and levirate as independent flags. A separate selector chooses which sage takes the first restriction. Neither allocation is asserted.
-/
namespace Talmud.DeafLevirQualification
open Catalog

def test (v : Person) (d s l : Prop) := (v=«rebbi-abba-mari» ∧ ((s ∧ d) ∨ (¬s ∧ l))) ∨ (v=«rebbi-mattaniah» ∧ ((s ∧ l) ∨ (¬s ∧ d)))

theorem criterion (d s l : Prop) :
    test «rebbi-abba-mari» d s l ∧ test «rebbi-mattaniah» d s l ↔ d ∧ l := by
  simp [test,«rebbi-abba-mari»,«rebbi-mattaniah»] at * <;> grind

theorem boundary (d s l : Prop) :
    (test «rebbi-abba-mari» d s l ∧ ¬test «rebbi-mattaniah» d s l) ↔ (¬(d ↔ l) ∧ (s ↔ d)) := by
  simp [test,«rebbi-abba-mari»,«rebbi-mattaniah»] at * <;> grind

end Talmud.DeafLevirQualification
