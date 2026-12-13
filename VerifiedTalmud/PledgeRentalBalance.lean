import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 80b:6. Abba Shaul permits renting a poor borrower’s collateral to reduce the debt progressively.
MODEL: Use actual nonnegative receipts and cap the remaining balance at zero. Account only for the outstanding debt, not disposition of surplus.
-/
namespace Talmud.PledgeRentalBalance
open Catalog

def test (v : Person) (d r b : Nat) := v=«abba-shaul» ∧ (b=d-r)

theorem criterion (d x y a b : Nat) (q : test «abba-shaul» d x a) (h : test «abba-shaul» a y b) :
    test «abba-shaul» d (x+y) b ∧ (b=0 ↔ d≤x+y) := by
  simp [test] at * <;> omega

theorem boundary (d r b : Nat) (q : test «abba-shaul» d r b) :
    d-b=min d r ∧ (b=d ↔ d=0 ∨ r=0) := by
  simp [test] at * <;> omega

end Talmud.PledgeRentalBalance
