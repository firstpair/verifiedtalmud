import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 166b:8. Abaye rules out the small-coin reading by scribal practice.
MODEL: Use only the two alternatives posed here. One istira equals four dinars in the English gloss. Do not claim uniqueness among all possible denominations.
-/
namespace Talmud.SixHundredUnits
open Catalog

def value (v : Person) (units perDinar : Nat) :=
  (if v=«abaye» then units*4*perDinar else units)+perDinar

theorem total (r : Nat) :
    value «abaye» 600 r=2401*r := by
  simp [value]; omega

theorem separation (n r : Nat) (h : 0<r) :
    value «abaye» n r=n+r ↔ n=0 := by
  simp [value]; constructor
  · intro k; have a:=Nat.mul_le_mul_left (n*4) h; omega
  · intro k; simp [k]

end Talmud.SixHundredUnits
