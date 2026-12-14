import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 103a:13-14. Rav Hisda reports Rav Yirmeya bar Abba’s two-clause blessing before an alternative interpretation.
MODEL: Let each flag stand for one adverse event, first domination and household doubt, then frightening thoughts and public misconduct. Select the alternative reading with the final flag.
-/
namespace Talmud.PsalmReadingIndependence
open Catalog

def test (v w : Person) (a b c d s : Prop) := v=«rav-chisda» ∧ w=«rav-yirmeyah-b-abba» ∧ ((s → ¬c ∧ ¬d) ∧ (¬s → ¬a ∧ ¬b))

theorem criterion (a b c d : Prop) :
    test «rav-chisda» «rav-yirmeyah-b-abba» a b c d False ∧ ¬test «rav-chisda» «rav-yirmeyah-b-abba» a b c d True ↔ ¬a ∧ ¬b ∧ (c ∨ d) := by
  simp [test,«rav-chisda»,«rav-yirmeyah-b-abba»] at * <;> grind

theorem boundary (a b c d : Prop) :
    (test «rav-chisda» «rav-yirmeyah-b-abba» a b c d False ↔ test «rav-chisda» «rav-yirmeyah-b-abba» a b c d True) ↔ ((a ∨ b) ↔ (c ∨ d)) := by
  simp [test,«rav-chisda»,«rav-yirmeyah-b-abba»] at * <;> grind

end Talmud.PsalmReadingIndependence
