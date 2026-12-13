import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 36b:9-11. Rabbi Yohanan explains the conditional choice attributed to Rabbi Yehuda by prior arrival.
MODEL: Use two arrival times and a twilight cutoff. Test whether exactly one direction is already fixed without subsequent choice.
-/
namespace Talmud.SageAlreadyArrived
open Catalog

def test (v w : Person) (e j t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((e≤t ∧ t<j) ∨ (j≤t ∧ t<e))

theorem criterion (e j t : Nat) :
    test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» e j t ↔ min e j≤t ∧ t<max e j := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem boundary (e j t : Nat) (q : test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» e j t) :
    e≠j ∧ ¬test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» e j (max e j) ∧ test «rabbi-yehudah-b-ilai» «rabbi-yochanan-b-napacha» e j (min e j) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.SageAlreadyArrived
