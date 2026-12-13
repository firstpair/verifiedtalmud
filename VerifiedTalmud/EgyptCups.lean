import VerifiedTalmud.Catalog

namespace Talmud.EgyptCups
open Catalog
set_option autoImplicit false

/- Use strictly ordered positions for the three assigned occasions. -/
def reading (speaker first middle : Person) (x y z : Nat) :=
  speaker = «rava» ∧ first = «moses» ∧ middle = «pharaoh-necho-ii» ∧ x < y ∧ y < z

theorem room (x z : Nat) :
    (∃ y, reading «rava» «moses» «pharaoh-necho-ii» x y z) ↔ x+2 ≤ z := by
  constructor
  · rintro ⟨y,_,_,_,a,b⟩
    omega
  · intro h
    exact ⟨x+1,rfl,rfl,rfl,by omega⟩

theorem middle_fixed (x y z : Nat)
    (h : reading «rava» «moses» «pharaoh-necho-ii» x y z) :
    (∀ w, reading «rava» «moses» «pharaoh-necho-ii» x w z → w=y) ↔ z=x+2 := by
  simp [reading] at h ⊢
  constructor
  · intro all
    have l := all (x+1) (by omega) (by omega)
    have r := all (z-1) (by omega) (by omega)
    omega
  · intros; omega

end Talmud.EgyptCups
