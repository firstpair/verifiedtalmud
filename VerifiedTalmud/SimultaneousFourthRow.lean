import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 3:4:5. The answer for Rav treats the four rows as planted together to avoid an earlier forbidden stage.
MODEL: Assume the first three planting times are ordered and no later than the fourth. Test the simultaneous answer separately from merely avoiding an interval with three planted.
-/
namespace Talmud.SimultaneousFourthRow
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rav» ∧ (a≤b ∧ b≤c ∧ c≤d ∧ a=d)

theorem criterion (a b c d : Nat) :
    test «rav» a b c d ↔ a=b ∧ b=c ∧ c=d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : a≤b) (k : b≤c) (q : c=d) :
    ¬test «rav» a b c d ↔ a<b ∨ b<c := by
  simp [test] at * <;> grind

end Talmud.SimultaneousFourthRow
