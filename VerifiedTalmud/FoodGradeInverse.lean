import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 33b:14-15. Rabbi Eliezer preserves the food’s grade. Rabbi Yehoshua assigns the second grade for the first two foods.
MODEL: Restrict to input grades one and two. Leave the third-grade distinction outside this comparison.
-/
namespace Talmud.FoodGradeInverse
open Catalog

def test (v : Person) (food result : Nat) := 1≤food ∧ food≤2 ∧ result=(if v=«rabbi-eliezer-b-hyrcanus» then food else 2)

theorem agreement (f r : Nat) :
    (test «rabbi-eliezer-b-hyrcanus» f r ∧ test «rabbi-yehoshua-b-hananyah» f r) ↔ f=2 ∧ r=2 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

theorem loss (f g r : Nat) (h : test «rabbi-eliezer-b-hyrcanus» f r) (k : test «rabbi-eliezer-b-hyrcanus» g r) :
    f=g ∧ (test «rabbi-yehoshua-b-hananyah» 1 2 ∧ test «rabbi-yehoshua-b-hananyah» 2 2) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

end Talmud.FoodGradeInverse
