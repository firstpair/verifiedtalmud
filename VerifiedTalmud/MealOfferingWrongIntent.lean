import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 11a:13. Rabbi Shimon compares the sinner’s and voluntary meal offerings to different models of wrong intent.
MODEL: Focus on validity alone in otherwise valid offerings, setting aside fulfillment of a donor’s obligation.
-/
namespace Talmud.MealOfferingWrongIntent
open Catalog

def test (v : Person) (s i : Prop) := v=«shimon-bar-yochai» ∧ (¬s ∨ ¬i)

theorem criterion (s i : Prop) :
    test «shimon-bar-yochai» False i ∧ ¬test «shimon-bar-yochai» s i ↔ s ∧ i := by
  simp [test] at * <;> grind

theorem boundary (s i : Prop) :
    test «shimon-bar-yochai» s i ∧ test «shimon-bar-yochai» (¬s) i ↔ ¬i := by
  simp [test] at * <;> grind

end Talmud.MealOfferingWrongIntent
