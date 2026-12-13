import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 116b:9-11. Rav Hisda appeals to appearance while Rava tests a stronger danger of confusion for a slaughtered tereifa.
MODEL: For otherwise permissible milk distinguish the appearance of eating a carcass from a risk of eating prohibited meat. Formalize Rava’s challenge as extending the restriction to the second ground.
-/
namespace Talmud.AppearanceRiskDistinction
open Catalog

def test (v : Person) (a r : Prop) := v=«rav-chisda» ∧ a ∨ v=«rava» ∧ (a ∨ r)

theorem criterion (a r : Prop) :
    test «rava» a r ∧ ¬test «rav-chisda» a r ↔ r ∧ ¬a := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

theorem boundary (a r : Prop) :
    test «rav-chisda» a r ∧ ¬test «rav-chisda» r a ∧ test «rava» r a ↔ a ∧ ¬r := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.AppearanceRiskDistinction
