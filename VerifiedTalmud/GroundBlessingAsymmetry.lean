import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40a:12-13. Rav Naḥman bar Yitzḥak connects Rabbi Yehuda’s ground principle with the after-the-fact blessing on tree fruit.
MODEL: Restrict to tree and ground fruit. Test the tree-specific and ground formulas only.
-/
namespace Talmud.GroundBlessingAsymmetry
open Catalog

def test (v : Person) (authority : Person) (treeFruit treeFormula : Prop) := v=«rav-nahman-b-yitzhak» ∧ authority=«rabbi-yehudah-b-ilai» ∧ (treeFormula → treeFruit)

theorem criterion (t f : Prop) :
    test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» t f ∧ ¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» f t ↔ t ∧ ¬f := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (f : Prop) :
    test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» True f ∧ test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» False f ↔ ¬f := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.GroundBlessingAsymmetry
