import VerifiedTalmud.Catalog

namespace Talmud.LoanPremium
open Catalog
set_option autoImplicit false

def share (p : Person) (l i c : Nat) := p=«amemar» ∧ (c=2*l+i)

theorem difference (l i c : Nat) (x : share «amemar» l i c) : c-(l+i)=l ∧ 2*(l+i)-c=i := by
  unfold share at *
  grind

theorem interval (l i c : Nat) (x : share «amemar» l i c) : (l+i<c ∧ c<2*(l+i)) ↔ 0<l ∧ 0<i := by
  unfold share at *
  grind

end Talmud.LoanPremium
