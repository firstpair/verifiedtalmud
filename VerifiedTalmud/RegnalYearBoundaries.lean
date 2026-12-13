import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 8a:10-13. The documentary readings of Rav Pappa and Rav Hisda are reconciled by different regnal new years.
MODEL: Count completed Nisan and Tishrei transitions from a synchronized baseline just before Nisan. In the intervening half-year Nisan has advanced first. Compare the year component of dates with other components held fixed.
-/
namespace Talmud.RegnalYearBoundaries
open Catalog

def test (v : Person) (n : Prop) (y k : Nat) := (v=«rav-pappa» ∧ y≤k ∨ v=«rav-chisda» ∧ (n → y+1≤k) ∧ (¬n → y≤k))

theorem criterion (n : Prop) (y k : Nat) :
    test «rav-pappa» n y k ∧ ¬test «rav-chisda» n y k ↔ n ∧ y=k := by
  simp [test,«rav-pappa»,«rav-chisda»] at * <;> grind

theorem boundary (n : Prop) (y k : Nat) (h : test «rav-pappa» n y k) :
    test «rav-chisda» n y (k+1) ∧ (¬test «rav-chisda» n y k → ¬test «rav-pappa» n (y+1) k) := by
  simp [test,«rav-pappa»,«rav-chisda»] at * <;> grind

end Talmud.RegnalYearBoundaries
