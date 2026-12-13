import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 93a:7. Rav Yehuda gives unequal numbers of strands on the two sides with reversed branching factors.
MODEL: Count terminal branches only. Compare the reported arrangement to any redistribution of five strands retaining those branching factors.
-/
namespace Talmud.BranchCountBalance
open Catalog

def test (v : Person) (r l : Nat) := v=«rav-yehudah-b-yechezkel» ∧ (r+l=5)

theorem criterion (r l : Nat) (q : test «rav-yehudah-b-yechezkel» r l) :
    2*r=3*l ↔ r=3 ∧ l=2 := by
  simp [test] at * <;> grind

theorem boundary (r l : Nat) (q : test «rav-yehudah-b-yechezkel» r l) :
    2*r+3*l=12 ↔ 2*r=3*l := by
  simp [test] at * <;> grind

end Talmud.BranchCountBalance
