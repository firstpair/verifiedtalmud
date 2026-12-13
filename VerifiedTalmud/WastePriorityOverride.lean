import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 140b:9. Rav Hisda and Rav Pappa compare cheaper alternatives, and the rejoinder gives bodily welfare priority.
MODEL: For bread and drink separately record a less costly feasible alternative and a countervailing bodily concern. Compare the initial objection and the rejoinder.
-/
namespace Talmud.WastePriorityOverride
open Catalog

def test (v : Person) (r b d x y : Prop) := (v=«rav-chisda» ∧ b ∧ (r → ¬x) ∨ v=«rav-pappa» ∧ d ∧ (r → ¬y))

theorem criterion (b d x y : Prop) :
    test «rav-chisda» False b d x y ∧ test «rav-pappa» False b d x y ∧ ¬test «rav-chisda» True b d x y ∧ ¬test «rav-pappa» True b d x y ↔ b ∧ d ∧ x ∧ y := by
  simp [test,«rav-chisda»,«rav-pappa»] at * <;> grind

theorem boundary (x y : Prop) :
    (test «rav-chisda» True True True x y ↔ test «rav-pappa» True True True x y) ↔ (x ↔ y) := by
  simp [test,«rav-chisda»,«rav-pappa»] at * <;> grind

end Talmud.WastePriorityOverride
