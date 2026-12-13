import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 39b:12-16. Rabbi Judah’s residual half and the account of reduced guarding are compared with the alternative of full liability.
MODEL: Use units admitting an exact half. Assume the guardian route and sufficient value for recovery. Contrast the readings without identifying the bare Rabbi Jacob.
-/
namespace Talmud.ResidualOxHalfShare
open Catalog

def test (v : Person) (r : Prop) (d x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ ((r ∧ 2*x=d ∨ ¬r ∧ x=d))

theorem criterion (d x y : Nat) (q : test «rabbi-yehudah-b-ilai» True d x) (h : test «rabbi-yehudah-b-ilai» False d y) :
    y-x=x ∧ (x=y ↔ d=0) := by
  simp [test] at * <;> grind

theorem boundary (d x k : Nat) (h : test «rabbi-yehudah-b-ilai» True d x) :
    test «rabbi-yehudah-b-ilai» True (d+2*k) (x+k) ∧ ¬test «rabbi-yehudah-b-ilai» True (d+1) k := by
  simp [test] at * <;> grind

end Talmud.ResidualOxHalfShare
