import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 30a:3-4. Rabbi Meir and Rabbi Yose differ about an added designation when the first expression precedes the second.
MODEL: The burnt offering designation stands throughout. Model whether the peace offering designation also takes effect given joint initial intent or a subsequent change of mind. Hold both expressions fixed.
-/
namespace Talmud.SequentialSubstituteIntent
open Catalog

def test (v : Person) (i j : Prop) := (v=«rabbi-meir» ∧ ¬j) ∨ (v=«rabbi-yose-b-chalafta» ∧ (i ↔ j))

theorem criterion (i j : Prop) :
    (test «rabbi-meir» i j ∧ test «rabbi-yose-b-chalafta» i j) ↔ ¬i ∧ ¬j := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (i j : Prop) (h : test «rabbi-yose-b-chalafta» i j) :
    (¬test «rabbi-meir» i j ↔ i) ∧ ¬test «rabbi-yose-b-chalafta» (¬i) j := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.SequentialSubstituteIntent
