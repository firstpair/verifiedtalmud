import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 53b:19-20. Rav Ḥisda distinguishes twilight ending the eleventh day from twilight ending the seventh.
MODEL: Use offsets zero through seventeen in a schematic cycle beginning with seven days of niddah. Compare the two possible days, wrapping at eighteen.
-/
namespace Talmud.TwilightJunctions
open Catalog

def test (v : Person) (i : Nat) := v=«rav-chisda» ∧ i<18 ∧ ¬(i<7 ↔ (i+1)%18<7)

theorem junction (i : Nat) :
    test «rav-chisda» i ↔ i=6 ∨ i=17 := by
  simp [test] at * <;> omega

theorem spacing (i j : Nat) (h : test «rav-chisda» i) (k : test «rav-chisda» j) (p : i<j) :
    j-i=11 ∧ i+18-j=7 := by
  simp [test] at * <;> omega

end Talmud.TwilightJunctions
