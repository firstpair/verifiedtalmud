import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22a:21-22. Rav Huna answers the cold obstacle with heated baths and Rav Hisda questions their validity.
MODEL: Test the suggested route against an objection excluding heated water, holding other requirements fixed.
-/
namespace Talmud.WarmBathObjection
open Catalog

def test (v : Person) (c w : Prop) := v=«rav-huna» ∧ (c ∨ w) ∨ v=«rav-chisda» ∧ c

theorem criterion (c w : Prop) :
    test «rav-huna» c w ∧ ¬test «rav-chisda» c w ↔ ¬c ∧ w := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (c w : Prop) :
    test «rav-huna» c w ∧ test «rav-chisda» c w ↔ c := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.WarmBathObjection
