import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 102a:13. Rabbi Yehuda gives the dyer who changed the color the lesser of expense and improvement.
MODEL: Use nonnegative money units, extending the piecewise rule continuously to equal amounts. Compare the owner’s residual improvement and the dyer’s uncovered cost.
-/
namespace Talmud.DyeExpenseDownside
open Catalog

def test (v : Person) (e i p : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (p≤e ∧ p≤i ∧ (p=e ∨ p=i))

theorem criterion (e i p : Nat) (h : test «rabbi-yehudah-b-ilai» e i p) :
    (e-p=0 ∨ i-p=0) ∧ i-p+e=e-p+i := by
  simp [test] at * <;> omega

theorem boundary (e i p q k : Nat) (h : test «rabbi-yehudah-b-ilai» e i p) (r : test «rabbi-yehudah-b-ilai» (e+k) i q) :
    q-p=min k (i-p) := by
  simp [test] at * <;> omega

end Talmud.DyeExpenseDownside
