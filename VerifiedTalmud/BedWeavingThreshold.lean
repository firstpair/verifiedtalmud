import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 10a:8-10. Rabbi Meir permits both weaving and tightening and Rabbi Yose restricts the work to tightening.
MODEL: Use a three-level comparison of work, 0 for no intervention, 1 for the operation called tightening and 2 for weaving. The physical definition of tightening remains disputed.
-/
namespace Talmud.BedWeavingThreshold
open Catalog

def test (v : Person) (n : Nat) := v=«rabbi-meir» ∧ n≤2 ∨ v=«rabbi-yose-b-chalafta» ∧ n≤1

theorem criterion (n : Nat) :
    test «rabbi-meir» n ∧ ¬test «rabbi-yose-b-chalafta» n ↔ n=2 := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (n m : Nat) (p : test «rabbi-meir» n) (q : test «rabbi-meir» m) :
    test «rabbi-yose-b-chalafta» (max n m) ↔ test «rabbi-yose-b-chalafta» n ∧ test «rabbi-yose-b-chalafta» m := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> omega

end Talmud.BedWeavingThreshold
