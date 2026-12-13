import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 12b:20-21. Abaye derives precedence from the extra reference to the regular offering.
MODEL: Compare frequencies in a common period with simultaneous opportunities, abstracting from competing sanctity considerations or ties.
-/
namespace Talmud.FrequencyPriorityChain
open Catalog

def test (v : Person) (x y : Nat) := v=«abaye» ∧ (y<x)

theorem criterion (x y z : Nat) (h : test «abaye» x y) (k : test «abaye» y z) :
    test «abaye» x z ∧ ¬test «abaye» z x ∧ z+2≤x := by
  simp [test] at * <;> omega

theorem boundary (x y k : Nat) (h : test «abaye» x y) :
    test «abaye» x (y+k) ↔ k<x-y := by
  simp [test] at * <;> omega

end Talmud.FrequencyPriorityChain
