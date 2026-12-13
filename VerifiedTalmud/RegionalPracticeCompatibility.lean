import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 4:1:13. Resh Lakish raises factionalism and Rabbi Yohanan’s response distinguishes mutually effective regional practices.
MODEL: Track both directions of retrospective acceptance rather than assuming local practices identical. Leave the separate Purim argument aside.
-/
namespace Talmud.RegionalPracticeCompatibility
open Catalog

def test (v w : Person) (a b : Prop) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yochanan-b-napacha» ∧ (a ∧ b)

theorem criterion (a b : Prop) :
    ¬test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» a b ∧ (a ∨ b) ↔ (a ↔ ¬b) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b c d : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» (a ∧ c) (b ∧ d) ↔ test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» a b ∧ test «rabbi-shimon-b-lakish» «rabbi-yochanan-b-napacha» c d := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RegionalPracticeCompatibility
