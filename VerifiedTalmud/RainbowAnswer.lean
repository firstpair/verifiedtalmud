import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77b:9. Rabbi Shimon rejects the affirmative rainbow answer as inconsistent with the identity claim. The narrator attributes the answer to humility.
MODEL: Compare a literal inference from the report with a report that can be positive for another reason. This formalizes the narrative only.
-/
namespace Talmud.RainbowAnswer
open Catalog

def test (v : Person) (seen modest report : Prop) := (v=«shimon-bar-yochai» ∧ (report ↔ seen)) ∨ (v=«rabbi-yehoshua-b-levi» ∧ (report ↔ seen ∨ modest))

theorem criterion (s m r : Prop) :
    test «rabbi-yehoshua-b-levi» s m r ∧ ¬test «shimon-bar-yochai» s m r ↔ ¬s ∧ m ∧ r := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (s m r : Prop) (h : test «rabbi-yehoshua-b-levi» s m r) (k : test «shimon-bar-yochai» s m r) :
    m → s := by
  simp [test,«shimon-bar-yochai»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.RainbowAnswer
