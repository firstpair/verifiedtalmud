import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102b:11-13. Rav Hisda limits disagreement to a utensil and Samuel favors Rabbi Yehuda. The pillow episode tests their combination.
MODEL: Model the challenge to replacement as the ground consensus or the stricter selection for a utensil. The reply rejects a premise, not the observed action.
-/
namespace Talmud.PillowDisagreement
open Catalog

def test (v w : Person) (g u s : Prop) := v=«rav-chisda» ∧ w=«shmuel-(amora)» ∧ (g ∨ u ∧ s)

theorem criterion (g u : Prop) :
    test «rav-chisda» «shmuel-(amora)» g u True ∧ ¬test «rav-chisda» «shmuel-(amora)» g u False ↔ u ∧ ¬g := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

theorem boundary (g u s : Prop) (q : g ∨ u) :
    ¬test «rav-chisda» «shmuel-(amora)» g u s ↔ ¬g ∧ ¬s := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

end Talmud.PillowDisagreement
