import VerifiedTalmud.Catalog

namespace Talmud.RavineWall
open Catalog
set_option autoImplicit false

/-! SOURCE Rami bar Abba in Rav Huna's name. MODEL integral heights
in handbreadths. The number per cubit is a parameter. -/
def reach (via : Person) (scale height offset limit : Nat) :=
  if via = «rami-b-abba» ∧ 4*scale ≤ height then offset + limit else limit

theorem extra (s h x l : Nat) :
    l < reach «rami-b-abba» s h x l ↔ 4*s ≤ h ∧ 0 < x := by
  simp [reach]
  split <;> omega

theorem wrong_units (s h x l : Nat) (k : 0 < x) (u : 1 ≤ s) :
    reach «rami-b-abba» s h x l < reach «rami-b-abba» 1 h x l ↔
    4 ≤ h ∧ h < 4*s := by
  simp [reach]
  split <;> split <;> omega

theorem added_height (s h x l delta : Nat) (k : 0 < x) :
    reach «rami-b-abba» s h x l < reach «rami-b-abba» s (h+delta) x l ↔
    h < 4*s ∧ 4*s-h ≤ delta := by
  simp [reach]
  split <;> split <;> omega

end Talmud.RavineWall
