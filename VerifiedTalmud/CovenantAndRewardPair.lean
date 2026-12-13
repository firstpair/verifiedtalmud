import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 2:4:8. Rabbi Yohanan and Rabbi Yudan son of Rabbi Shimon connect oral and written obligations with covenant and reward.
MODEL: No assignment of speakers. Keep guarding and performing written teaching distinct, with a common oral condition.
-/
namespace Talmud.CovenantAndRewardPair
open Catalog

def test (v w : Person) (o g p c r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yehuda-b-rabbi-shimon» ∧ ((c ↔ o ∧ g) ∧ (r ↔ o ∧ p))

theorem criterion (o g p c r : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-yehuda-b-rabbi-shimon» o g p c r) :
    (c ↔ r) ↔ (¬o ∨ (g ↔ p)) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehuda-b-rabbi-shimon»] at * <;> grind

theorem boundary (o g p c r : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-yehuda-b-rabbi-shimon» o g p c r) (q : g ∨ p) :
    (¬c ∧ ¬r) ↔ ¬o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yehuda-b-rabbi-shimon»] at * <;> grind

end Talmud.CovenantAndRewardPair
