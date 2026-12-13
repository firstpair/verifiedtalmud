import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 93a:8-9. Abaye or Rav Yehuda reports three strands restricted for fat and two for blood with different prospects of rectification.
MODEL: Retain both possible speakers as alternatives. Count the blood cases resolved by the stated treatment, without assigning it to the three other cases.
-/
namespace Talmud.StrandRestrictionCounts
open Catalog

def test (v : Person) (x n : Nat) := (v=«abaye» ∨ v=«rav-yehudah-b-yechezkel») ∧ x≤2 ∧ n+x=5

theorem criterion (x n : Nat) (q : test «abaye» x n) :
    3≤n ∧ (n=3 ↔ x=2) := by
  simp [test,«abaye»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (x n : Nat) (q : test «rav-yehudah-b-yechezkel» x n) :
    test «abaye» x n ∧ (test «abaye» (x+1) (n-1) ↔ 3<n) := by
  simp [test,«abaye»,«rav-yehudah-b-yechezkel»] at * <;> grind

end Talmud.StrandRestrictionCounts
