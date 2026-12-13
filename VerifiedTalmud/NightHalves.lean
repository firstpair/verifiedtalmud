import VerifiedTalmud.Catalog

namespace Talmud.NightHalves
open Catalog
set_option autoImplicit false

def halves (p : Person) (n b r : Nat) := p=«rav» ∧ b+r=n ∧ b=r

theorem unique (n b r i x : Nat) (a : halves «rav» n b r) (g : halves «rav» n i x) : b=i ∧ r=x ∧ n=b+b := by
  unfold halves at *
  grind

theorem earlier (n b r t : Nat) (a : halves «rav» n b r) : t<b ↔ t+t<n := by
  unfold halves at *
  grind

end Talmud.NightHalves
