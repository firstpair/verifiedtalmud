import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 71a:7. The second-clause reading attributed through Resh Lakish applies Rabbi Yehoshua’s dish division in both directions.
MODEL: Count each of two qualifying dishes once in units of half an olive. Compare against one obligation for a pooled amount in a single lapse.
-/
namespace Talmud.DishDivisionDualEffect
open Catalog

def test (v w : Person) (x y n : Nat) := v=«rabbi-shimon-b-lakish» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ ((2≤x ∧ 2≤y ∧ n=2) ∨ (x<2 ∧ y<2 ∧ n=0) ∨ ((2≤x ↔ y<2) ∧ n=1))

theorem criterion (x y : Nat) :
    test «rabbi-shimon-b-lakish» «rabbi-yehoshua-b-hananyah» x y 0 ∧ 2≤x+y ↔ x=1 ∧ y=1 := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (x y : Nat) (h : test «rabbi-shimon-b-lakish» «rabbi-yehoshua-b-hananyah» x y 2) :
    4≤x+y ∧ (x+y=4 ↔ x=2 ∧ y=2) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.DishDivisionDualEffect
