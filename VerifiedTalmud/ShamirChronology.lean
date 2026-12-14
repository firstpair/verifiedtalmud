import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48b:10. Rabbi Yehuda reads the whole stones as evidence of Solomon’s use of the shamir, whose disappearance is linked to the destruction.
MODEL: Take the use as an attestation within an availability interval ending at the destruction. No absolute dates or further construction details are assumed.
-/
namespace Talmud.ShamirChronology
open Catalog

def test (v w : Person) (s u d : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«king-solomon» ∧ (s≤u ∧ u<d)

theorem criterion (s u d : Nat) (h : test «rabbi-yehudah-b-ilai» «king-solomon» s u d) :
    u-s<d-s ∧ d-u≤d-s := by
  simp [test,«rabbi-yehudah-b-ilai»,«king-solomon»] at * <;> grind

theorem boundary (s u d x : Nat) (h : test «rabbi-yehudah-b-ilai» «king-solomon» s u d) :
    test «rabbi-yehudah-b-ilai» «king-solomon» s (u+x) d ↔ x<d-u := by
  simp [test,«rabbi-yehudah-b-ilai»,«king-solomon»] at * <;> grind

end Talmud.ShamirChronology
