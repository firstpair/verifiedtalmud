import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 1:1:5. Rabbi Ulla’s exchange distinguishes one arrival of funds from three withdrawals.
MODEL: Use simultaneous arrival at a and three strictly ordered withdrawals at x, y and z with funds available for the first. This is the reply’s timing scenario, not evidence for actual travel speeds.
-/
namespace Talmud.TreasuryArrivalWindows
open Catalog

def test (v : Person) (a x y z : Nat) := v=«rebbi-ulla» ∧ (a≤x ∧ x<y ∧ y<z)

theorem criterion (a x y z : Nat) (h : test «rebbi-ulla» a x y z) :
    z-a≥2 ∧ a<y ∧ a<z := by
  simp [test] at * <;> omega

theorem boundary (a x y z : Nat) (h : test «rebbi-ulla» a x y z) :
    a≤x ∧ ¬test «rebbi-ulla» y x y z := by
  simp [test] at * <;> omega

end Talmud.TreasuryArrivalWindows
