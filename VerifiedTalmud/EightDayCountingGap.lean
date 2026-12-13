import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 54a:11-13. Rav Adda bar Yitzhak explains the stated fifteen in forty-eight against the alternative fourteen by admitting overlapping clean days.
MODEL: Use a single reported cycle with twenty-four days of each kind. Compare additive totals over independent identical records, not an extrapolation of physiology.
-/
namespace Talmud.EightDayCountingGap
open Catalog

def test (n a b : Nat) := a=15*n ∧ b=14*n

theorem criterion (n a b : Nat) (q : test n a b) :
    a-b=n ∧ 24*n-b=(24*n-a)+n := by
  simp [test] at * <;> grind

theorem boundary (n a b : Nat) (q : test n a b) (h : 0<n) :
    b<a ∧ 3*a<48*n ∧ 4*b>48*n := by
  simp [test] at * <;> grind

end Talmud.EightDayCountingGap
