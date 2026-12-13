import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121b:6-8. Rabbi Hanina ben Dosa appeals to Nehunya’s work, but another child’s death by thirst limits a proposed generalization.
MODEL: Test a protection principle covering the daughter in the cistern. Let g extend it to all water-related adversity, including thirst. d and s mean survival of the daughter and son in the respective episodes. No claim of historical causation.
-/
namespace Talmud.WellMeritScope
open Catalog

def test (v w : Person) (g d s : Prop) := v=«rabbi-chanina-b-dosa» ∧ w=«rabbi-nehunya-the-well-digger» ∧ (d ∧ (g → s))

theorem criterion (g d : Prop) :
    test «rabbi-chanina-b-dosa» «rabbi-nehunya-the-well-digger» g d False ↔ d ∧ ¬g := by
  simp [test,«rabbi-chanina-b-dosa»,«rabbi-nehunya-the-well-digger»] at * <;> grind

theorem boundary (d s : Prop) :
    test «rabbi-chanina-b-dosa» «rabbi-nehunya-the-well-digger» False d s ∧ ¬test «rabbi-chanina-b-dosa» «rabbi-nehunya-the-well-digger» True d s ↔ d ∧ ¬s := by
  simp [test,«rabbi-chanina-b-dosa»,«rabbi-nehunya-the-well-digger»] at * <;> grind

end Talmud.WellMeritScope
