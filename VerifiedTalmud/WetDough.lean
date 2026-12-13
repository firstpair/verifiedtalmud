import VerifiedTalmud.Catalog

namespace Talmud.WetDough
open Catalog
set_option autoImplicit false

/- Compare point-like and extended readings of the mixing stage.
   Neither the length of the stage nor a late consequence is specified. -/
def atMix (p : Person) (start finish lift : Nat) :=
  p = «rebbi-yose-b-qasarta» ∧ start ≤ lift ∧ lift ≤ finish

theorem two_stages (a b c d t : Nat) :
    atMix «rebbi-yose-b-qasarta» a b t ∧ atMix «rebbi-yose-b-qasarta» c d t ↔
      atMix «rebbi-yose-b-qasarta» (max a c) (min b d) t := by
  simp [atMix]
  omega

theorem precision (a b : Nat) (h : a ≤ b) :
    (∀ t, atMix «rebbi-yose-b-qasarta» a b t → t=a) ↔ b=a := by
  constructor
  · intro all
    exact all b ⟨rfl,h,Nat.le_refl _⟩
  · simp [atMix]
    omega

end Talmud.WetDough
