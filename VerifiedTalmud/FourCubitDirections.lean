import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 8:3:6. The two a fortiori arguments run from a find to a gift and from a gift to a find respectively.
MODEL: Within four cubits test the two implications separately, retaining a distinction between transfer by another’s will and unilateral acquisition. No final ruling follows.
-/
namespace Talmud.FourCubitDirections
open Catalog

def test (v : Person) (find gift : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (find → gift) ∨ v=«rabbi-shimon-b-lakish» ∧ (gift → find)

theorem criterion (f g : Prop) :
    test «rabbi-yochanan-b-napacha» f g ∧ test «rabbi-shimon-b-lakish» f g ↔ (f ↔ g) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (f g : Prop) :
    test «rabbi-yochanan-b-napacha» f g ∧ ¬test «rabbi-shimon-b-lakish» f g ↔ g ∧ ¬f := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.FourCubitDirections
