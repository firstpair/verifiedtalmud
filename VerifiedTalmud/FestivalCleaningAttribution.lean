import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:2:15. Rav Hisda assigns the cited allowance to Rabbi Yehuda while Shmuel reads it as common ground for cleaning.
MODEL: Distinguish attribution from permission. Compare compatibility with exclusion of other authorities, only under Shmuel’s limited purpose. Nothing is inferred about other activities.
-/
namespace Talmud.FestivalCleaningAttribution
open Catalog

def test (v : Person) (c g : Prop) := c ∧ (v=«rav-chisda» ∧ ¬g ∨ v=«shmuel-(amora)» ∧ g)

theorem criterion (c g : Prop) :
    (test «rav-chisda» c g ∨ test «shmuel-(amora)» c g) ∧ ¬(test «rav-chisda» c g ∧ test «shmuel-(amora)» c g) ↔ c := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c g x y : Prop) (h : test «rav-chisda» c g) (k : test «shmuel-(amora)» x y) :
    (c ↔ x) ∧ ¬(g ↔ y) ∧ ¬test «rav-chisda» c y := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

end Talmud.FestivalCleaningAttribution
