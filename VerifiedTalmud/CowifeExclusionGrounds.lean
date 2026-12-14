import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 1:1:25. Rabbi Meir’s general exclusion is invoked against distinguishing an independent fertility impediment from a forbidden relationship.
MODEL: Flags mark the two exclusions. Compare the general bar to levirate of the co-wife with the narrower proposed reading, assuming no other impediment.
-/
namespace Talmud.CowifeExclusionGrounds
open Catalog

def test (v : Person) (r f n : Prop) := v=«rabbi-meir» ∧ (((n ∧ r) ∨ (¬n ∧ (r ∨ f))))

theorem criterion (r f : Prop) :
    test «rabbi-meir» r f False ∧ ¬test «rabbi-meir» r f True ↔ f ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (r f : Prop) :
    (test «rabbi-meir» r f False ↔ test «rabbi-meir» r f True) ↔ (test «rabbi-meir» r f False ↔ test «rabbi-meir» r (¬f) False) ∨ (¬r ∧ ¬f) := by
  simp [test] at * <;> grind

end Talmud.CowifeExclusionGrounds
