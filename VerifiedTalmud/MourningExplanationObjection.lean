import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 101a:5. Rabbi Yehuda and Rabbi Shimon object that the common mourning explanation would extend to all three offerings.
MODEL: Model only the common-cause objection, without deciding between other reasons.
-/
namespace Talmud.MourningExplanationObjection
open Catalog

def test (v w : Person) (m : Prop) (n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«shimon-bar-yochai» ∧ n≤3 ∧ (m → n=3)

theorem criterion (m : Prop) (n : Nat) (h : test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» m n) (q : n<3) :
    ¬m := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» True n ∧ test «rabbi-yehudah-b-ilai» «shimon-bar-yochai» False n ↔ n=3 := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.MourningExplanationObjection
