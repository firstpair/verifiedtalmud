import VerifiedTalmud.Catalog

namespace Talmud.KetinaHearing
open Catalog
set_option autoImplicit false

def continueCase (p : Person) (u a b : Nat) := p=«rav-ketina» ∧ u≤a ∧ b<u

theorem drop (u a b : Nat) (h : continueCase «rav-ketina» u a b) : b<a ∧ a-b>a-u ∧ ¬continueCase «rav-ketina» u b a := by
  unfold continueCase at *
  grind

theorem threshold (a b : Nat) : (∃ u, continueCase «rav-ketina» u a b) ↔ b<a := by
  constructor
  · rintro ⟨u,_,x,y⟩
    omega
  · exact fun h => ⟨a,rfl,by omega,h⟩

end Talmud.KetinaHearing
