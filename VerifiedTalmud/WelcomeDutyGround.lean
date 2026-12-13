import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 77a:4. Rabbi Yehuda distinguishes the masculine forms. Rabbi Shimon invokes the customary duty to go out and greet.
MODEL: Within the two peoples at issue compare the textual and social grounds for exclusion. Treat a change in custom as hypothetical only.
-/
namespace Talmud.WelcomeDutyGround
open Catalog

def test (v : Person) (male expected : Prop) := v=«rabbi-yehudah-b-ilai» ∧ male ∨ v=«shimon-bar-yochai» ∧ expected

theorem criterion (m e : Prop) :
    (test «rabbi-yehudah-b-ilai» m e ↔ test «shimon-bar-yochai» m e) ↔ (e ↔ m) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m e : Prop) :
    test «rabbi-yehudah-b-ilai» m e ∧ ¬test «shimon-bar-yochai» m e ∨ test «shimon-bar-yochai» m e ∧ ¬test «rabbi-yehudah-b-ilai» m e ↔ (m ↔ ¬e) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.WelcomeDutyGround
