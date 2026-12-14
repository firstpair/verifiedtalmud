import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 32b:10-12. Rabbi Eliezer’s inclusion of negligible benefits explains the wider vow.
MODEL: Classify uses as food preparation, ordinary nonfood use or a normally overlooked favor such as passage. For the wider vow include all three.
-/
namespace Talmud.GratuitousUseDistinction
open Catalog

def test (v : Person) (f n g : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (f ∨ n ∨ g)

theorem criterion (f n g : Prop) :
    test «rabbi-eliezer-b-hyrcanus» f n g ∧ ¬f ↔ ¬f ∧ (n ∨ g) := by
  simp [test] at * <;> grind

theorem boundary (f n g : Prop) :
    test «rabbi-eliezer-b-hyrcanus» f n g ∧ ¬test «rabbi-eliezer-b-hyrcanus» f n False ↔ g ∧ ¬f ∧ ¬n := by
  simp [test] at * <;> grind

end Talmud.GratuitousUseDistinction
