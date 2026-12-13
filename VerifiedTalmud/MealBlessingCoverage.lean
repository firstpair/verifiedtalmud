import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 111b:16-17. One of the two diners invokes Rabbi Hiyya’s rule that bread covers foods and wine covers drinks.
MODEL: Record the two covering blessings and select the class of item. Do not assign either act to a named diner.
-/
namespace Talmud.MealBlessingCoverage
open Catalog

def test (v : Person) (f b x : Prop) := v=«rabbi-chiyya» ∧ (f ∧ b ∨ ¬f ∧ x)

theorem criterion (b x : Prop) :
    test «rabbi-chiyya» True b x ∧ test «rabbi-chiyya» False b x ↔ b ∧ x := by
  simp [test] at * <;> grind

theorem boundary (f b x : Prop) :
    test «rabbi-chiyya» f b x ∧ ¬test «rabbi-chiyya» (¬f) b x ↔ (f ↔ b) ∧ (b ↔ ¬x) := by
  simp [test] at * <;> grind

end Talmud.MealBlessingCoverage
