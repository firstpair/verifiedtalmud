import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 55b:1-3. The baraita singles out baking as the model for separate liability for each individual act, including smoothing.
MODEL: Count distinct stages once in a single preparation. Compare with one aggregate liability whenever any stage occurs.
-/
namespace Talmud.LeavenStagePartition
open Catalog

def counts (stages separate pooled : Nat) := separate=stages ∧ pooled=if stages=0 then 0 else 1

theorem criterion (s a p : Nat) (h : counts s a p) :
    a=p ↔ s≤1 := by
  simp [counts] at * <;> grind

theorem boundary (s a p : Nat) (h : counts s a p) :
    a-p=3 ↔ s=4 := by
  simp [counts] at * <;> grind

/-!
SOURCE: Menachot 55b:14-16. Rav Ashi reverses the proposed order of generalization and detail. The broader formulation then adds cases.
MODEL: Contrast narrowing to the specific class and expanding to the general class. Assume the specific cases form a subset.
-/
def test (v : Person) (specific general selected : Nat) := v=«rav-ashi» ∧ specific≤general ∧ selected=general

theorem extraCriterion (s g t : Nat) (h : test «rav-ashi» s g t) :
    (t>s ↔ s≠g) ∧ t-s=g-s := by
  simp [test] at * <;> grind

theorem extraBoundary (s g t k : Nat) (h : test «rav-ashi» s g t) :
    test «rav-ashi» (s+k) g t ↔ k≤g-s := by
  simp [test] at * <;> grind

end Talmud.LeavenStagePartition
