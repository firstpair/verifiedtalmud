import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63b:13-15. The passage from Ben Sira contrasts a large circle with a single confidant among a thousand.
MODEL: As a numerical reading of the proverb take one per thousand as an upper bound, not an empirical assertion. For combining two circles assume disjoint membership.
-/
namespace Talmud.ConfidantProportion
open Catalog

def test (v : Person) (n c : Nat) := v=«ben-sira» ∧ (1000*c≤n)

theorem criterion (n c x y : Nat) (q : test «ben-sira» n c) (h : test «ben-sira» x y) :
    test «ben-sira» (n+x) (c+y) ∧ ((n+x)-1000*(c+y)=(n-1000*c)+(x-1000*y)) := by
  simp [test] at * <;> omega

theorem boundary (n c x y : Nat) (q : test «ben-sira» n c) (h : test «ben-sira» x y) :
    test «ben-sira» (n+x) (c+y+1) ↔ 1000≤(n-1000*c)+(x-1000*y) := by
  simp [test] at * <;> omega

end Talmud.ConfidantProportion
