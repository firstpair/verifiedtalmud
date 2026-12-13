import VerifiedTalmud.Catalog

namespace Talmud.RevenueWitness
open Catalog
set_option autoImplicit false

def settlement (p : Person) (mine others paid recovered : Nat) :=
  p = «rava» ∧ paid = mine + others ∧ recovered = others

theorem net (a b x y : Nat) (h : settlement «rava» a b x y) :
    x-y = a ∧ (x = y ↔ a = 0) := by
  unfold settlement at h
  omega

theorem unknown_shares (x y : Nat) :
    (∃ a b, settlement «rava» a b x y) ↔ y ≤ x := by
  constructor
  · rintro ⟨a,b,h⟩
    unfold settlement at h
    omega
  · intro h
    exact ⟨x-y,y,rfl,by omega,rfl⟩

end Talmud.RevenueWitness
