import VerifiedTalmud.Catalog

namespace Talmud.GrainAllotment
open Catalog
set_option autoImplicit false

def eligible (p : Person) (olive grain : Nat) :=
  p = «rava» ∧ olive ≤ grain

theorem split (u total : Nat) :
    (∃ a b, total = a+b ∧ eligible «rava» u a ∧ eligible «rava» u b) ↔
    u+u ≤ total := by
  unfold eligible
  constructor
  · rintro ⟨a,b,x,⟨_,y⟩,_,z⟩
    omega
  · intro x
    exact ⟨u,total-u,by omega,⟨rfl,by omega⟩,rfl,by omega⟩

theorem pigeonhole (u a b : Nat) (h : 2*u ≤ a+b) :
    eligible «rava» u a ∨ eligible «rava» u b := by
  unfold eligible at *
  grind

end Talmud.GrainAllotment
