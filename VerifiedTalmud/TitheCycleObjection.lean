import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:2:15. Shmuel bar Abba presses the second-tithe analogy for years three and six. Rabbi Yose distinguishes years with other tithes.
MODEL: Compare the proposed calendars for one seven-year cycle, leaving the identities at the names in the text.
-/
namespace Talmud.TitheCycleObjection
open Catalog

def test (allTithes : Prop) (y : Nat) := 1≤y ∧ y<7 ∧ (allTithes ∨ y≠3 ∧ y≠6)

theorem criterion (y : Nat) :
    test True y ∧ ¬test False y ↔ y=3 ∨ y=6 := by
  simp [test] at * <;> grind

theorem boundary (y : Nat) (h : 1≤y) (k : y≤7) :
    ¬test True y ∧ ¬test False y ↔ y=7 := by
  simp [test] at * <;> grind

end Talmud.TitheCycleObjection
