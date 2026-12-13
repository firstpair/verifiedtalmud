import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 5:2:5. Zeira transmits that dew in rain season does not require repetition but the opposite substitution does.
MODEL: Compare only dew and rain mentions. Assume the matching mention never triggers this correction.
-/
namespace Talmud.DewRainAsymmetry
open Catalog

def test (v : Person) (rainSeason rainMention : Prop) := v=«rav-zera» ∧ ¬rainSeason ∧ rainMention

theorem criterion (s m : Prop) :
    (test «rav-zera» s m ∨ test «rav-zera» m s) ↔ ¬(s ↔ m) := by
  simp [test] at * <;> grind

theorem boundary (s m : Prop) :
    (¬test «rav-zera» s m ∧ ¬test «rav-zera» (¬s) (¬m)) ↔ (s ↔ m) := by
  simp [test] at * <;> grind

end Talmud.DewRainAsymmetry
