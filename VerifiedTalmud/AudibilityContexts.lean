import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 7:6:5. Samuel and Rav explain Rabbi Tarfon’s category by neighbors hearing speech or by audibility between beds in the specified context.
MODEL: Treat the reported acoustic and contextual facts independently without equating distance with audibility.
-/
namespace Talmud.AudibilityContexts
open Catalog

def test (v : Person) (n b c : Prop) := v=«shmuel-(amora)» ∧ n ∨ v=«rav» ∧ b ∧ c

theorem criterion (n b c : Prop) :
    test «shmuel-(amora)» n b c ∧ ¬test «rav» n b c ↔ n ∧ (¬b ∨ ¬c) := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (n b : Prop) :
    (test «shmuel-(amora)» n b True ↔ test «rav» n b True) ∧ (test «shmuel-(amora)» n b False ↔ test «rav» n b False) ↔ ¬n ∧ ¬b := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.AudibilityContexts
