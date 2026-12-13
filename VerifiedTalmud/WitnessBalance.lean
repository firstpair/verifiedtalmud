import VerifiedTalmud.Catalog

namespace Talmud.WitnessBalance
open Catalog
set_option autoImplicit false

def disputed (p : Person) (c w : Nat) := p=«rabbi-chiyya» ∧ 0<w ∧ w<c

theorem half (c w : Nat) (h : disputed «rabbi-chiyya» c w) : c-w=w ↔ c=2*w := by
  unfold disputed at *
  grind

theorem reverse (c w : Nat) (h : disputed «rabbi-chiyya» c w) : disputed «rabbi-chiyya» c (c-w) ∧ c-(c-w)=w := by
  unfold disputed at *
  grind

end Talmud.WitnessBalance
