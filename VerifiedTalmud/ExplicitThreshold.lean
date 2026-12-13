import VerifiedTalmud.Catalog

namespace Talmud.ExplicitThreshold
open Catalog
set_option autoImplicit false

def gap (p : Person) (u x : Nat) := p=«rava» ∧ 0<x ∧ x<u

theorem possible (u : Nat) : (∃ x, gap «rava» u x) ↔ 2≤u := by
  constructor
  · rintro ⟨x,_,h,k⟩
    omega
  · intro h
    exact ⟨1,rfl,by omega,by omega⟩

theorem combine (u x y : Nat) (h : gap «rava» u x) (k : gap «rava» u y) : ¬gap «rava» u (x+y) ↔ u≤x+y ∧ x+y+2≤2*u := by
  unfold gap at *
  grind

end Talmud.ExplicitThreshold
