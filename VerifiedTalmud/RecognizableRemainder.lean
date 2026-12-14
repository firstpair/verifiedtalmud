import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 37b:16-18. Abaye’s comparison with Rabbi Shimon’s pile is met by pointing to its identifiable perimeter.
MODEL: Count units which could be designated in either outcome. For the two fruits each alternative occupies one distinct fruit. For the pile the possible designations are confined to a core of size k. Test for guaranteed excluded produce only.
-/
namespace Talmud.RecognizableRemainder
open Catalog

def test (v : Person) (n k x : Nat) := (v=«abaye» ∧ 2≤n ∧ n-2=x ∨ v=«shimon-bar-yochai» ∧ k≤n ∧ n-k=x)

theorem criterion (n k x y : Nat) (h : test «abaye» n k x) (q : test «shimon-bar-yochai» n k y) :
    x=y ↔ k=2 := by
  simp [test,«abaye»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n k x y : Nat) (h : test «abaye» n k x) (q : test «shimon-bar-yochai» n k y) :
    x=0 ∧ 0<y ↔ n=2 ∧ k<n := by
  simp [test,«abaye»,«shimon-bar-yochai»] at * <;> grind

end Talmud.RecognizableRemainder
