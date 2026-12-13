import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:1:7. Jonah distinguishes reading without translation from an actual translation in error.
MODEL: Test when reading can stand without correction on this ground. The error flag matters only when there is a translation.
-/
namespace Talmud.TranslationCorrection
open Catalog

def test (v : Person) (translated error : Prop) := v=«rabbi-yonah» ∧ ¬(translated ∧ error)

theorem criterion (t e : Prop) :
    test «rabbi-yonah» False e ∧ ¬test «rabbi-yonah» t e ↔ t ∧ e := by
  simp [test] at * <;> grind

theorem boundary (t : Prop) :
    (test «rabbi-yonah» t False ↔ test «rabbi-yonah» t True) ↔ ¬t := by
  simp [test] at * <;> grind

end Talmud.TranslationCorrection
