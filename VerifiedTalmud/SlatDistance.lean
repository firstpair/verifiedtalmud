import VerifiedTalmud.Catalog

namespace Talmud.SlatDistance
open Catalog
set_option autoImplicit false

def slats (a b : Nat) := (a<3 ∧ b<3)

theorem maximum (a b : Nat) : slats a b ↔ max a b≤2 := by
  unfold slats at *
  grind

theorem insert (w : Nat) : (∃ a b : Nat, a+b=w ∧ slats a b) ↔ w≤4 := by
  unfold slats
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro h
    exact ⟨min 2 w,w-min 2 w,by omega⟩

end Talmud.SlatDistance
