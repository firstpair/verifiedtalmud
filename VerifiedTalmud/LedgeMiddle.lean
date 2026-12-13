import VerifiedTalmud.Catalog

namespace Talmud.LedgeMiddle
open Catalog
set_option autoImplicit false

def middle (p : Person) (wall ledge : Nat) :=
  p = «rav-nachman-b-yaakov» ∧ 10 ≤ ledge ∧ ledge+10 ≤ wall

theorem existsMiddle (w : Nat) : (∃ z, middle «rav-nachman-b-yaakov» w z) ↔ 20 ≤ w := by
  constructor
  · rintro ⟨z,_,a,b⟩
    omega
  · intro h
    exact ⟨10,rfl,by decide,h⟩

theorem unique (z : Nat) : middle «rav-nachman-b-yaakov» 20 z ↔ z=10 := by
  unfold middle at *
  grind

end Talmud.LedgeMiddle
