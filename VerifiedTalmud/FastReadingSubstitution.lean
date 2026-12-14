import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 31b:2. Abaye’s reported practice pairs a different Torah reading with a different prophetic reading from Rav’s.
MODEL: Track whether the Torah portion is Deuteronomy and the prophetic portion Jeremiah, restricting the latter to Jeremiah or Isaiah. Leave the Torah choice open for Rav’s answer.
-/
namespace Talmud.FastReadingSubstitution
open Catalog

def test (v : Person) (t j : Prop) := (v=«rav» ∧ ¬j) ∨ (v=«abaye» ∧ t ∧ j)

theorem criterion (t j : Prop) :
    ¬test «rav» t j ∧ ¬test «abaye» t j ↔ j ∧ ¬t := by
  simp [test,«rav»,«abaye»] at * <;> grind

theorem boundary (t j : Prop) (h : test «rav» t j) :
    (test «abaye» t (¬j) ↔ t) ∧ ¬test «abaye» (¬t) j := by
  simp [test,«rav»,«abaye»] at * <;> grind

end Talmud.FastReadingSubstitution
