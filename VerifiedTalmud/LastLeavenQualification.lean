import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 73b:5-6. Abaye qualifies Rabbi Eliezer’s last-component rule by requiring prior removal of the forbidden leaven.
MODEL: Consider the joint leavening case with neither portion independently sufficient. Compare simple last-element permission with the qualified reading.
-/
namespace Talmud.LastLeavenQualification
open Catalog

def test (v : Person) (l r : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ l ∨ v=«abaye» ∧ l ∧ r

theorem criterion (l r : Prop) :
    test «rabbi-eliezer-b-hyrcanus» l r ∧ ¬test «abaye» l r ↔ l ∧ ¬r := by
  simp [test,«abaye»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (l r : Prop) :
    (test «abaye» l r ↔ test «abaye» (¬l) r) ↔ ¬r := by
  simp [test,«abaye»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.LastLeavenQualification
