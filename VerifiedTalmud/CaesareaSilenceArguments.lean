import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 6:6:4. The two reports in Rav Hisda’s name draw opposite inferences from the Caesarea court considering the case but issuing no prohibition.
MODEL: Compare Hanina’s premise that concern would elicit prohibition with Yose’s premise that taking up the case requires concern. Flags h and y activate the premises separately. The court’s conduct is fixed.
-/
namespace Talmud.CaesareaSilenceArguments
open Catalog

def test (v : Person) (h y c : Prop) := v=«rav-chisda» ∧ ((h → ¬c) ∧ (y → c))

theorem criterion (h y : Prop) :
    (test «rav-chisda» h y True ∨ test «rav-chisda» h y False) ↔ ¬(h ∧ y) := by
  simp [test] at * <;> grind

theorem boundary (h y : Prop) :
    test «rav-chisda» h y True ∧ test «rav-chisda» h y False ↔ ¬h ∧ ¬y := by
  simp [test] at * <;> grind

end Talmud.CaesareaSilenceArguments
