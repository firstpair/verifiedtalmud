import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:6:6. Rabbi adds kingship. Rabbi Yehoshua ben Levi requires all the mentions and a concluding formula.
MODEL: Fix the Exodus. Compare the explicit kingship requirement with its incorporation alongside the sea, firstborn and formula.
-/
namespace Talmud.MorningMentionRequirements
open Catalog

def test (v : Person) (k s b f : Prop) := v=«rabi» ∧ k ∨ v=«rabbi-yehoshua-b-levi» ∧ k ∧ s ∧ b ∧ f

theorem criterion (k s b f : Prop) :
    test «rabi» k s b f ∧ ¬test «rabbi-yehoshua-b-levi» k s b f ↔ k ∧ (¬s ∨ ¬b ∨ ¬f) := by
  simp [test,«rabi»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (k s b : Prop) :
    test «rabbi-yehoshua-b-levi» k s b True ∧ ¬test «rabbi-yehoshua-b-levi» k s b False ↔ k ∧ s ∧ b := by
  simp [test,«rabi»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.MorningMentionRequirements
