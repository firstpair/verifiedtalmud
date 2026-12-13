import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 1:2:1. Rabbi Yehoshua distinguishes what he personally heard from the ruling that follows Rabbi Eliezer.
MODEL: Compare the scope of reported tradition only, using separate flags for the four statuses in order. The narrower report does not imply an opposing ruling.
-/
namespace Talmud.ExactTimingTradition
open Catalog

def test (v : Person) (a p n o : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (a ∨ p ∨ n ∨ o) ∨ v=«rabbi-yehoshua-b-hananyah» ∧ a

theorem criterion (a p n o : Prop) :
    test «rabbi-eliezer-b-hyrcanus» a p n o ∧ ¬test «rabbi-yehoshua-b-hananyah» a p n o ↔ ¬a ∧ (p ∨ n ∨ o) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (a p n o : Prop) :
    (test «rabbi-yehoshua-b-hananyah» a p n o → test «rabbi-eliezer-b-hyrcanus» a p n o) ∧ ((test «rabbi-eliezer-b-hyrcanus» a p n o ↔ test «rabbi-yehoshua-b-hananyah» a p n o) ↔ ((p ∨ n ∨ o) → a)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ExactTimingTradition
