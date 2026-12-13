import VerifiedTalmud.Catalog

namespace Talmud.PaidMerchant
open Catalog
set_option autoImplicit false

def merchant (p : Person) (n w c r i : Nat) := p=«rav-pappa» ∧ (w=4*n ∧ i=c+r ∧ 0<n)

theorem double_charge (n w c r i : Nat) (x : merchant «rav-pappa» n w c r i) : i < c+r+w ∧ 100*w = 4*(100*n) := by
  unfold merchant at *
  grind

theorem recover (n w c r i : Nat) (x : merchant «rav-pappa» n w c r i) : w % 4=0 ∧ w/4=n ∧ i-c=r := by
  unfold merchant at *
  grind

end Talmud.PaidMerchant
