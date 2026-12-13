import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 63a:23. Abba bar Zavda criticizes concentrating all gifts on one priest.
MODEL: Use two possible recipients and nonempty integral allocations. Model only concentration, without a causal prediction.
-/
namespace Talmud.SinglePriestConcentration
open Catalog

def test (v : Person) (first second : Nat) := v=«rebbi-abba-b-zavida» ∧ 0<first+second ∧ (first=0 ∨ second=0)

theorem criterion (a b : Nat) (_h : 0<a+b) :
    ¬test «rebbi-abba-b-zavida» a b ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> grind

theorem boundary (a k : Nat) (_h : k≤a) (_m : 0<a) :
    ¬test «rebbi-abba-b-zavida» (a-k) k ↔ 0<k ∧ k<a := by
  simp [test] at * <;> grind

end Talmud.SinglePriestConcentration
