import VerifiedTalmud.Catalog

namespace Talmud.MinimalRedemption
open Catalog
set_option autoImplicit false

def redeem (p : Person) (u a c : Nat) := p=«rabbi-acha-b-ulla» ∧ (0<u ∧ a=90*u ∧ c=100*u)

theorem gap (u a c : Nat) (x : redeem «rabbi-acha-b-ulla» u a c) : c-a=10*u ∧ a<c := by
  unfold redeem at *
  grind

theorem nominal (u a c : Nat) (x : redeem «rabbi-acha-b-ulla» u a c) : a+1<c ∧ 0<c-(a+1) := by
  unfold redeem at *
  grind

end Talmud.MinimalRedemption
