import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 21b:18-19. Rabbi Yohanan reports Rabbi Shimon ben Yohai’s accumulated blood test, distinguished from the tube case by the usual route.
MODEL: Reconstruct only the comparison offered here. Both an ordinary route and the specified finding are needed. The next proposed tannaitic dispute remains separate.
-/
namespace Talmud.TissueTubeDistinction
open Catalog

def test (v w : Person) (u b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«shimon-bar-yochai» ∧ (u ∧ b)

theorem criterion (u b : Prop) :
    test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» True b ∧ ¬test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» u b ↔ b ∧ ¬u := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (u b : Prop) :
    (test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» u b ↔ test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» u (¬b)) ↔ ¬u := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TissueTubeDistinction
