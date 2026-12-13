import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 40a:14-15. Rav Nahman bar Isaac identifies Rabbi Yehuda’s account of wheat as the reason for distinguishing the tree blessing.
MODEL: Compare the proposed tree description t with the blessing test of a persistent branch p that produces again r. Restrict the comparison to this proposed inference.
-/
namespace Talmud.WheatBranchCriterion
open Catalog

def test (v w : Person) (t p r : Prop) := v=«rav-nahman-b-yitzhak» ∧ w=«rabbi-yehudah-b-ilai» ∧ (t ∧ ¬(p ∧ r))

theorem criterion (p r : Prop) :
    test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» True p r ↔ ¬p ∨ ¬r := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p r : Prop) (q : test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» True p r) :
    ¬test «rav-nahman-b-yitzhak» «rabbi-yehudah-b-ilai» True True r ↔ r ∧ ¬p := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.WheatBranchCriterion
