import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22b:11-12. Rav Pappa proposes his nine kav while Rav Huna son of Rav Yehoshua claims no need of either measure.
MODEL: Compare eligibility on just these grounds under the stricter reported group rule and its rejection. Do not equate the poured quantity with immersion or resolve other requirements.
-/
namespace Talmud.GracePurityAlternatives
open Catalog

def test (v : Person) (g : Prop) := v=«rav-pappa» ∧ ¬g ∨ v=«rav-huna-b-r-yehoshua»

theorem criterion (g : Prop) :
    test «rav-huna-b-r-yehoshua» g ∧ ¬test «rav-pappa» g ↔ g := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (g h : Prop) :
    (test «rav-pappa» g ∧ test «rav-pappa» h ↔ ¬g ∧ ¬h) ∧ test «rav-huna-b-r-yehoshua» g ∧ test «rav-huna-b-r-yehoshua» h := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.GracePurityAlternatives
