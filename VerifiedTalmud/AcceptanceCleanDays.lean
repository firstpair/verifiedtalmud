import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 66a:22. Rava requires seven clean days after assent to marriage.
MODEL: Use elapsed whole days from assent and a current uninterrupted run, counting only days after assent. Model this component alone, assuming continuation without interruption for projections.
-/
namespace Talmud.AcceptanceCleanDays
open Catalog

def test (v : Person) (e r : Nat) := v=«rava» ∧ (7≤e ∧ 7≤r)

theorem criterion (e r k : Nat) :
    test «rava» (e+k) (r+k) ↔ 7-e≤k ∧ 7-r≤k := by
  simp [test] at * <;> grind

theorem boundary (e r : Nat) :
    ¬test «rava» e r ∧ test «rava» (e+1) (r+1) ↔ (e=6 ∧ 6≤r) ∨ (r=6 ∧ 6≤e) := by
  simp [test] at * <;> grind

end Talmud.AcceptanceCleanDays
