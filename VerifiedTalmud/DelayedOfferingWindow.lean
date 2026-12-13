import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 2:9:4. Rabbi Abbahu transmits Rabbi Yohanan’s thirty-day delayed dedication as a proposed analogy.
MODEL: Test an intervening disposition within thirty elapsed days for the designated object only. Do not transfer the result to personal vows.
-/
namespace Talmud.DelayedOfferingWindow
open Catalog

def test (v w : Person) (s t : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ s≤t ∧ t<s+30

theorem criterion (s t n : Nat) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» s t) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» s (t+n) ↔ t-s+n<30 := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (s t : Nat) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» s t ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» s (t+1) ↔ t=s+29 := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DelayedOfferingWindow
