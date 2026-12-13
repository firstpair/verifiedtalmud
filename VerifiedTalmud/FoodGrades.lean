import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 14a:1. Rabbi Eliezer preserves the ingested grade. Rabbi Yehoshua yields second grade for both first and second.
MODEL: Compare the first two inputs only and exclude the special third-grade conditions.
-/
namespace Talmud.FoodGrades
open Catalog

def test (v : Person) (grade : Nat) := if v=«rabbi-eliezer-b-hyrcanus» then grade else 2

theorem first (n : Nat) (h : 1≤n) (k : n≤2) :
    test «rabbi-eliezer-b-hyrcanus» n≠test «rabbi-yehoshua-b-hananyah» n ↔ n=1 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

theorem loss (a b : Nat) (h : a≠b) :
    test «rabbi-yehoshua-b-hananyah» a=test «rabbi-yehoshua-b-hananyah» b ∧ test «rabbi-eliezer-b-hyrcanus» a≠test «rabbi-eliezer-b-hyrcanus» b := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> omega

end Talmud.FoodGrades
