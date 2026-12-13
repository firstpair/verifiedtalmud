import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 24a:7-8. The discussion reconciles two teachings by distinguishing a spouse from another person under Rav Yosef but raises a difficulty for Shmuel.
MODEL: In the adult cases compare permission after turning away, with the second teaching requiring a barrier. Model only the challenge as put here.
-/
namespace Talmud.ShemaSeparationReadings
open Catalog

def test (v : Person) (s b : Prop) := s ∨ b ∨ v=«shmuel-(amora)»

theorem criterion (s b : Prop) :
    test «shmuel-(amora)» s b ∧ ¬test «rav-yosef-b-chiyya» s b ↔ ¬s ∧ ¬b := by
  simp [test,«rav-yosef-b-chiyya»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s r : Prop) :
    test «rav-yosef-b-chiyya» s False ∧ ¬test «rav-yosef-b-chiyya» r False ↔ s ∧ ¬r ∧ test «shmuel-(amora)» r False := by
  simp [test,«rav-yosef-b-chiyya»,«shmuel-(amora)»] at * <;> grind

end Talmud.ShemaSeparationReadings
