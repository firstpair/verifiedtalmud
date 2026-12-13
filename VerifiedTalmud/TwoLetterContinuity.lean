import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 12:4:1. The Mishnah requires two enduring letters in one lapse and contrasts Rabbi Eliezer with Rabbi Yehoshua on the disputed medium.
MODEL: Hold readability fixed. Treat the disputed medium as the only additional question, with ordinary recorded letters admitted by both.
-/
namespace Talmud.TwoLetterContinuity
open Catalog

def test (v : Person) (l m : Prop) (n : Nat) := 2≤n ∧ l ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rabbi-yehoshua-b-hananyah» ∧ ¬m)

theorem criterion (l m : Prop) (n : Nat) :
    test «rabbi-eliezer-b-hyrcanus» l m n ∧ ¬test «rabbi-yehoshua-b-hananyah» l m n ↔ l ∧ m ∧ 2≤n := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (l m : Prop) (n : Nat) :
    test «rabbi-eliezer-b-hyrcanus» l m n ∧ ¬test «rabbi-eliezer-b-hyrcanus» l m (n-1) ∧ ¬test «rabbi-yehoshua-b-hananyah» l m n ↔ l ∧ m ∧ n=2 := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.TwoLetterContinuity
