import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 18a:8-9. The baraita contrasts the seventh day’s comprehensive cessation with selective restrictions on the other days.
MODEL: Represent the proposed allocation on one intermediate day by counts of prohibited and permitted work categories in a finite exhaustive partition. Require at least one of each as an explicit selective reading.
-/
namespace Talmud.IntermediateLaborPartition
open Catalog

def test (n p : Nat) := 0<p ∧ p<n

theorem criterion (n p : Nat) (q : test n p) :
    2≤n ∧ test n (n-p) := by
  simp [test] at * <;> grind

theorem boundary (n p : Nat) (q : test n p) :
    ¬test n (p+1) ↔ n-p=1 := by
  simp [test] at * <;> grind

end Talmud.IntermediateLaborPartition
