import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 3:1:8. Rabbi Yehoshua ben Levi distinguishes a ground for exclusion from his personal refusal to apply it.
MODEL: Let n count unanswered calls through the third in this episode, g the cited ground and a the contemplated action absent restraint r. Do not generalize three calls to a universal deadline.
-/
namespace Talmud.UnansweredSummonsGround
open Catalog

def test (v : Person) (g r a : Prop) (n : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (n≤3 ∧ (g ↔ n=3) ∧ (a ↔ g ∧ ¬r))

theorem criterion (g r a : Prop) (n : Nat) (q : test «rabbi-yehoshua-b-levi» g r a n) :
    (g ∧ ¬a ↔ n=3 ∧ r) := by
  simp [test] at * <;> grind

theorem boundary (g a : Prop) (n : Nat) :
    test «rabbi-yehoshua-b-levi» g True False n ∧ test «rabbi-yehoshua-b-levi» g False a n ↔ n≤3 ∧ (g ↔ n=3) ∧ (a ↔ n=3) := by
  simp [test] at * <;> grind

end Talmud.UnansweredSummonsGround
