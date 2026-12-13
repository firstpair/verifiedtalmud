import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 97a:12-13. Rav Ketina gives one millennium of desolation and Abaye gives two.
MODEL: Hold the preceding six millennia fixed for comparison. Count elapsed years after the six, with the upper endpoint excluded. No prediction of historical dates.
-/
namespace Talmud.MillenniumLengths
open Catalog

def test (v : Person) (year : Nat) := 6000≤year ∧ year<6000+(if v=«rav-ketina» then 1000 else 2000)

theorem interval (y : Nat) :
    (test «abaye» y ∧ ¬test «rav-ketina» y) ↔ 7000≤y ∧ y<8000 := by
  simp [test,«rav-ketina»,«abaye»] at * <;> omega

theorem shift (y : Nat) :
    test «rav-ketina» y ↔ test «abaye» (y+1000) ∧ ¬test «rav-ketina» (y+1000) := by
  simp [test,«rav-ketina»,«abaye»] at * <;> omega

end Talmud.MillenniumLengths
