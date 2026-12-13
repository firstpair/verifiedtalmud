import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:1:2. Rabbi Hiyya adds matching states of awareness to the Mishnah’s mixed cases.
MODEL: Test coverage of the two error-versus-intent classifications only. No other condition follows.
-/
namespace Talmud.PairedIntentCoverage
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-chiyya» ∧ ((a ∧ b) ∨ (¬a ∧ ¬b))

theorem criterion (a b : Prop) :
    test «rabbi-chiyya» a b ↔ ¬((a ∧ ¬b) ∨ (¬a ∧ b)) := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabbi-chiyya» a b ↔ test «rabbi-chiyya» (¬a) (¬b) := by
  simp [test] at * <;> grind

end Talmud.PairedIntentCoverage
