import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 18a:19-20. Rav and Shmuel allow Greek for all beyond the language-specific examples.
MODEL: Test the language condition for two hearers, assuming either a Greek reading or a language each understands. Other performance conditions are fixed.
-/
namespace Talmud.UniversalGreekReading
open Catalog

def test (v w : Person) (g a b : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((g ∨ a) ∧ (g ∨ b))

theorem criterion (a b : Prop) :
    test «rav» «shmuel-(amora)» True a b ∧ ¬test «rav» «shmuel-(amora)» False a b ↔ ¬a ∨ ¬b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (g a b : Prop) :
    (test «rav» «shmuel-(amora)» g a b ↔ test «rav» «shmuel-(amora)» g (¬a) b) ↔ g ∨ ¬b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.UniversalGreekReading
