import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 82a:8-10. Abaye reads Rabbi Meir’s fire shard as larger than Rabbi Yose’s liquid measure.
MODEL: Assume a common ordered size scale and inclusive size tests for the two uses. Compare only the ordering defended by Abaye, with no conversion between capacities and dimensions.
-/
namespace Talmud.ShardOrderConsequences
open Catalog

def test (v : Person) (m y x : Nat) := y<m ∧ (v=«rabbi-meir» ∧ m≤x ∨ v=«rabbi-yose-b-chalafta» ∧ y≤x)

theorem criterion (m y x : Nat) :
    test «rabbi-yose-b-chalafta» m y x ∧ ¬test «rabbi-meir» m y x ↔ y≤x ∧ x<m := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (m y x k : Nat) (q : test «rabbi-yose-b-chalafta» m y x) :
    test «rabbi-meir» m y (x+k) ↔ m-x≤k := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ShardOrderConsequences
