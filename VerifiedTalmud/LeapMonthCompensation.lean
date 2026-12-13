import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 9b:7-9. Rav Mesharshiyya balances a full leap month against another month under Aherim’s weekday shifts.
MODEL: Use the four-day baseline and test reductions of at most six days from the added thirty against the five-day shift.
-/
namespace Talmud.LeapMonthCompensation
open Catalog

def test (v : Person) (d r : Nat) := v=«rav-mesharshiya» ∧ (r≤6 ∧ (d+30-r)%7=5)

theorem criterion (r : Nat) :
    test «rav-mesharshiya» 4 r ↔ r=1 := by
  simp [test] at * <;> omega

theorem boundary (r : Nat) :
    test «rav-mesharshiya» 4 r ↔ (r≤6 ∧ (4+29)%7=(4+30-r)%7) := by
  simp [test] at * <;> omega

end Talmud.LeapMonthCompensation
