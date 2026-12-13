import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 8:5:2. Rav Huna reports Rav’s attribution to Rabbi Meir except the changed personal or city names.
MODEL: Use the reported chapter scope only. Exclusion from a blanket attribution does not establish a contrary opinion.
-/
namespace Talmud.ChapterException
open Catalog

def test (v : Person) (author : Person) (personal city : Prop) := v=«rav» ∧ author=«rabbi-meir» ∧ ¬personal ∧ ¬city

theorem merge (a b c d : Prop) :
    test «rav» «rabbi-meir» (a ∨ c) (b ∨ d) ↔ test «rav» «rabbi-meir» a b ∧ test «rav» «rabbi-meir» c d := by
  simp [test,«rav»,«rabbi-meir»] at * <;> grind

theorem repair (p c : Prop) :
    (test «rav» «rabbi-meir» False c ∧ ¬test «rav» «rabbi-meir» p c) ↔ p ∧ ¬c := by
  simp [test,«rav»,«rabbi-meir»] at * <;> grind

end Talmud.ChapterException
