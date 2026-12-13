import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:5:12. The challenge to Rabbi Yohanan’s position tests both possible bases for a woman’s access to tithe.
MODEL: Let p indicate distribution to priests and l the Levite route. Compare access guaranteed under uncertainty with access on at least one possible status. Assume the two mentioned statuses exhaust the case.
-/
namespace Talmud.PriestLeviEitherWay
open Catalog

def test (v : Person) (u p l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((u ∧ p ∧ l) ∨ (¬u ∧ (p ∨ l)))

theorem criterion (p l : Prop) :
    test «rabbi-yochanan-b-napacha» False p l ∧ ¬test «rabbi-yochanan-b-napacha» True p l ↔ ¬(p ↔ l) := by
  simp [test] at * <;> grind

theorem boundary (l : Prop) (h : test «rabbi-yochanan-b-napacha» False False l) :
    ¬test «rabbi-yochanan-b-napacha» True False l ∧ test «rabbi-yochanan-b-napacha» True True l := by
  simp [test] at * <;> grind

end Talmud.PriestLeviEitherWay
