import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:17. Rabbi Yohanan and Resh Lakish choose opposite offerings in the sequence of five.
MODEL: Count non-selected offerings before and after the selected one. Track the four as voluntary funds or rejected according to the report, not as additional atonements.
-/
namespace Talmud.FirstAndLastAtonement
open Catalog

def test (v : Person) (a b d r : Nat) := (v=«rabbi-yochanan-b-napacha» ∧ a=0 ∧ b=4 ∧ d=b ∧ r=0) ∨ (v=«rabbi-shimon-b-lakish» ∧ a=4 ∧ b=0 ∧ d=0 ∧ r=a)

theorem criterion (a b d r : Nat) (h : test «rabbi-yochanan-b-napacha» a b d r ∨ test «rabbi-shimon-b-lakish» a b d r) :
    a+b=d+r ∧ d+r+1=5 ∧ (a=0 ↔ r=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b d r : Nat) (h : test «rabbi-yochanan-b-napacha» a b d r) :
    test «rabbi-shimon-b-lakish» b a r d ∧ ¬test «rabbi-shimon-b-lakish» b a d r := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FirstAndLastAtonement
