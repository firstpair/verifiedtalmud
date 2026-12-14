import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 14b:23. Rav Ashi treats the two timing descriptions as one measure with different initial conditions.
MODEL: Compare the duration of the ready-cloth routine with the combined retrieval and examination times of the alternative. No absolute lengths assumed.
-/
namespace Talmud.EqualPeriodReconciliation
open Catalog

def test (v : Person) (d r e : Nat) := v=«rav-ashi» ∧ (d=r+e)

theorem criterion (d r e : Nat) (q : test «rav-ashi» d r e) :
    r≤d ∧ e=d-r ∧ (r>0 ↔ e<d) := by
  simp [test] at * <;> grind

theorem boundary (d r e x y : Nat) (q : test «rav-ashi» d r e) (k : y≤e) :
    test «rav-ashi» d (r+x) (e-y) ↔ x=y := by
  simp [test] at * <;> grind

end Talmud.EqualPeriodReconciliation
