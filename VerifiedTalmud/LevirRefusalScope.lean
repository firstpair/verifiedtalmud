import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:2:2. Rabbi Yohanan, Rav and Resh Lakish are assigned different wordings of a minor’s refusal.
MODEL: Follow the distinction between rejecting both marriages and rejecting the levir while affirming the earlier marriage. Model which report applies rather than a general law of refusal.
-/
namespace Talmud.LevirRefusalScope
open Catalog

def test (v : Person) (l r : Prop) := l ∧ (v=«rabbi-yochanan-b-napacha» ∧ ¬r ∨ (v=«rav» ∨ v=«rabbi-shimon-b-lakish») ∧ r)

theorem criterion (l r : Prop) :
    (test «rabbi-yochanan-b-napacha» l r ∨ test «rav» l r) ↔ l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (l r : Prop) (h : test «rabbi-yochanan-b-napacha» l r) :
    ¬test «rabbi-shimon-b-lakish» l r ∧ test «rabbi-shimon-b-lakish» l (¬r) ∧ test «rav» l (¬r) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.LevirRefusalScope
