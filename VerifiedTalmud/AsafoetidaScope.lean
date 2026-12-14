import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 20:3:3. Rav Huna permits the drink and Shmuel regards the ingredient itself as ordinary food.
MODEL: Track explicit coverage by the drink ruling or by the food rationale. Distinguish an added premise identifying the food classification with a Sabbath permission, without drawing health conclusions.
-/
namespace Talmud.AsafoetidaScope
open Catalog

def test (v : Person) (d f p : Prop) := v=«rav-huna» ∧ d ∨ v=«shmuel-(amora)» ∧ f ∧ p

theorem criterion (d f p : Prop) :
    test «shmuel-(amora)» d f p ∧ ¬test «rav-huna» d f p ↔ f ∧ p ∧ ¬d := by
  simp [test,«rav-huna»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d f : Prop) :
    test «rav-huna» d f False ∧ test «shmuel-(amora)» d f True ↔ d ∧ f := by
  simp [test,«rav-huna»,«shmuel-(amora)»] at * <;> grind

end Talmud.AsafoetidaScope
