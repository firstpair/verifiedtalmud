import VerifiedTalmud.Catalog

namespace Talmud.TitheLookback
open Catalog
set_option autoImplicit false

def suspect (p : Person) (use check : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ use ≤ check ∧ check ≤ use+24

theorem overlap (a b : Nat) (h : a ≤ b) :
    (∃ t, suspect «rabbi-yochanan-b-napacha» t a ∧ suspect «rabbi-yochanan-b-napacha» t b) ↔ b ≤ a+24 := by
  constructor
  · rintro ⟨t,⟨_,x,_⟩,_,_,y⟩
    omega
  · intro j
    exact ⟨a,by simp [suspect,h,j]⟩

theorem between (a b c t : Nat) (x : suspect «rabbi-yochanan-b-napacha» a t) (z : suspect «rabbi-yochanan-b-napacha» c t) (ab : a ≤ b) (bc : b ≤ c) :
    suspect «rabbi-yochanan-b-napacha» b t := by
  unfold suspect at *
  grind

end Talmud.TitheLookback
