import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 59b:16. Rabbi Meir’s dependence on posture lies between Rabbi Yose’s unconditional attribution and Rabbi Shimon’s refusal.
MODEL: Test only whether attribution is available in this baraita. A true flag represents sitting.
-/
namespace Talmud.PostureAttributionSplit
open Catalog

def test (v : Person) (s : Prop) := (v=«rabbi-meir» ∧ s) ∨ v=«rabbi-yose-b-chalafta»

theorem criterion (s : Prop) :
    ((test «rabbi-meir» s ↔ test «rabbi-yose-b-chalafta» s) ∧ ¬(test «rabbi-meir» s ↔ test «shimon-bar-yochai» s)) ↔ s := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (s t : Prop) :
    ((test «rabbi-meir» s ↔ test «rabbi-yose-b-chalafta» s) ∧ (test «rabbi-meir» t ↔ test «shimon-bar-yochai» t)) ∨ ((test «rabbi-meir» s ↔ test «shimon-bar-yochai» s) ∧ (test «rabbi-meir» t ↔ test «rabbi-yose-b-chalafta» t)) ↔ ¬(s ↔ t) := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.PostureAttributionSplit
