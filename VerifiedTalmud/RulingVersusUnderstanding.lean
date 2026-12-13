import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:8:13. The discussion following Samuel’s warning compares understanding a precedent with absence of disagreement.
MODEL: Compare Mana’s proposed criterion with the respondent’s qualification for acting. Neither is presented as Samuel’s settled rule.
-/
namespace Talmud.RulingVersusUnderstanding
open Catalog

def test (v : Person) (reply understands disputed : Prop) := v=«shmuel-(amora)» ∧ (reply ∧ ¬disputed ∨ ¬reply ∧ understands)

theorem criterion (u d : Prop) :
    test «shmuel-(amora)» True u d ∧ ¬test «shmuel-(amora)» False u d ↔ ¬u ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (u d : Prop) :
    (test «shmuel-(amora)» True u d ↔ test «shmuel-(amora)» False u d) ↔ (u ↔ ¬d) := by
  simp [test] at * <;> grind

end Talmud.RulingVersusUnderstanding
