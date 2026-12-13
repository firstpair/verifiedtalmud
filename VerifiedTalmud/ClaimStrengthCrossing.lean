import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 14a:9. Rabban Gamliel gives priority to a definite claim. Rabbi Yehoshua gives priority to compound doubt.
MODEL: Interpolate the easier cases monotonically from the stated limiting cases for this question of priestly marriage only.
-/
namespace Talmud.ClaimStrengthCrossing
open Catalog

def test (v : Person) (certain compound : Prop) := v=«rabban-gamliel» ∧ certain ∨ v=«rabbi-yehoshua-b-hananyah» ∧ compound

theorem criterion (c d : Prop) :
    (test «rabban-gamliel» c d ↔ test «rabbi-yehoshua-b-hananyah» c d) ↔ (c ↔ d) := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (c d : Prop) (h : test «rabban-gamliel» c d ∧ ¬test «rabbi-yehoshua-b-hananyah» c d) :
    test «rabbi-yehoshua-b-hananyah» (¬c) (¬d) ∧ ¬test «rabban-gamliel» (¬c) (¬d) := by
  simp [test,«rabban-gamliel»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ClaimStrengthCrossing
