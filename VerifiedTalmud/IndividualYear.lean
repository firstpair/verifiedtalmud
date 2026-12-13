import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 27b:3-4. Rav’s reading allows the firstborn’s year to enter the next calendar year.
MODEL: Use equal-length years and index birth from day zero. Exclude the separate extension for a late blemish.
-/
namespace Talmud.IndividualYear
open Catalog

def test (v : Person) (birth period day : Nat) := v=«rav» ∧ birth≤day ∧ day<birth+period

theorem overlap (b p i : Nat) (h : b<p) :
    test «rav» b p (p+i) ↔ i<b := by
  simp [test] at * <;> omega

theorem boundary (b p : Nat) (h : b<p) :
    test «rav» b p (b+p-1) ∧ ¬test «rav» b p (b+p) := by
  simp [test] at * <;> omega

end Talmud.IndividualYear
