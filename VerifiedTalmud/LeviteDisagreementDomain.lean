import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 28a:16. Rabbi’s statement is reread to restrict the disagreement between Rabbi Judah and Rabbi Shimon to movable property.
MODEL: Test whether each category is a point of disagreement. Compare the proposed broad inference with the final restriction, without deriving general powers of dedication.
-/
namespace Talmud.LeviteDisagreementDomain
open Catalog

def test (v w : Person) (b m : Prop) := v=«rabbi-yehudah-b-ilai» ∧ w=«shimon-bar-yochai» ∧ (b ∨ m)

theorem criterion (m : Prop) :
    test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» True m ∧ ¬test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» False m ↔ ¬m := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (b m : Prop) :
    test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» b m ∧ test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» b (¬m) ↔ b := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LeviteDisagreementDomain
