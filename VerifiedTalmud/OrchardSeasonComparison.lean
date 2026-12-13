import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:2:1. Rabbi Yehoshua compares shaping to the fifth year while Rabbi Shimon appeals to permission to work the tree.
MODEL: Compare affirmative grounds for shaping in the sixth year. Treat permission for ordinary tree work as sufficient, without asserting an exclusive calendar.
-/
namespace Talmud.OrchardSeasonComparison
open Catalog

def test (v : Person) (f t : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ f ∨ v=«shimon-bar-yochai» ∧ t

theorem criterion (f t : Prop) (q : t → f) :
    test «shimon-bar-yochai» f t → test «rabbi-yehoshua-b-hananyah» f t := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (f t : Prop) :
    (test «rabbi-yehoshua-b-hananyah» f t ∨ test «shimon-bar-yochai» f t) ∧ ¬(test «rabbi-yehoshua-b-hananyah» f t ∧ test «shimon-bar-yochai» f t) ↔ (f ↔ ¬t) := by
  simp [test,«rabbi-yehoshua-b-hananyah»,«shimon-bar-yochai»] at * <;> grind

end Talmud.OrchardSeasonComparison
