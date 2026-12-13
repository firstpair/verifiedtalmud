import VerifiedTalmud.Catalog

namespace Talmud.RiverBalance
open Catalog
set_option autoImplicit false

def excess (p : Person) (r s : Nat) := p=«rav» ∧ s<r

theorem rain (r s k : Nat) (x : ¬excess «rav» r s) : excess «rav» (r+k) s ↔ s-r<k := by
  unfold excess at *
  grind

theorem threshold (r s k : Nat) (x : excess «rav» r s) : ¬excess «rav» r (s+k) ↔ r-s≤k := by
  unfold excess at *
  grind

end Talmud.RiverBalance
