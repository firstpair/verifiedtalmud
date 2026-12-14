import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 34a:11. The surviving opening on this side identifies a disagreement between Rabbi Ami and Rabbi Yitzhak Nappaha but says only that one spoke.
MODEL: Test identification under a binary opposition of the two positions concerning Rabbi Yehuda. No content from the continuation or attribution by order is assumed.
-/
namespace Talmud.UnattributedJordanDispute
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabbi-ammi» ∧ w=«rabbi-yitzhak-nappaha» ∧ (¬(a ↔ b))

theorem criterion (a b : Prop) (q : test «rabbi-ammi» «rabbi-yitzhak-nappaha» a b) :
    test «rabbi-ammi» «rabbi-yitzhak-nappaha» b a ∧ ¬test «rabbi-ammi» «rabbi-yitzhak-nappaha» a a := by
  simp [test,«rabbi-ammi»,«rabbi-yitzhak-nappaha»] at * <;> grind

theorem boundary (a b c : Prop) (q : test «rabbi-ammi» «rabbi-yitzhak-nappaha» a b) (k : test «rabbi-ammi» «rabbi-yitzhak-nappaha» c b) :
    (a ↔ c) ∧ ¬test «rabbi-ammi» «rabbi-yitzhak-nappaha» c a := by
  simp [test,«rabbi-ammi»,«rabbi-yitzhak-nappaha»] at * <;> grind

end Talmud.UnattributedJordanDispute
