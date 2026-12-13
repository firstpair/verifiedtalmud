import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 81a:2. Sheizvi reports Yoḥanan on the first consumer’s principal and addition and the second consumer’s fuel-value transfer to the first.
MODEL: Keep the addition as a parameter to avoid fixing its denominator. Assume fuel value never exceeds principal and calculate net outlays.
-/
namespace Talmud.PlumPaymentTransfers
open Catalog

def test (v : Person) (authority : Person) (base extra fuel first second : Nat) := v=«rav-sheizvi» ∧ authority=«rabbi-yochanan-b-napacha» ∧ fuel≤base ∧ first+fuel=base+extra ∧ second=fuel

theorem criterion (b e f x y : Nat) (_h : test «rav-sheizvi» «rabbi-yochanan-b-napacha» b e f x y) :
    x+y=b+e ∧ e≤x := by
  simp [test,«rav-sheizvi»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (b e f x y : Nat) (_h : test «rav-sheizvi» «rabbi-yochanan-b-napacha» b e f x y) :
    x=b ↔ y=e := by
  simp [test,«rav-sheizvi»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PlumPaymentTransfers
