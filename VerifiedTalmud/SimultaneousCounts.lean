import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 33b:3-4. The objection infers double liability for simultaneous prohibitions under Rabbi Shimon even though he differs from Rabbi Yose on inclusive ones.
MODEL: Count separate instances of each kind under the passage’s proposed reading. Compare one or two liabilities per instance, not punishment.
-/
namespace Talmud.SimultaneousCounts
open Catalog

def test (v : Person) (i s n : Nat) := v=«rabbi-yose-b-chalafta» ∧ n=2*i+2*s ∨ v=«shimon-bar-yochai» ∧ n=i+2*s

theorem criterion (i s n m : Nat) (h : test «rabbi-yose-b-chalafta» i s n) (q : test «shimon-bar-yochai» i s m) :
    n-m=i ∧ m-(i+s)=s := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (i s n m k : Nat) (h : test «rabbi-yose-b-chalafta» i s n) (q : test «shimon-bar-yochai» i s m) (r : k≤i) :
    test «rabbi-yose-b-chalafta» (i-k) (s+k) n ∧ test «shimon-bar-yochai» (i-k) (s+k) (m+k) := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.SimultaneousCounts
