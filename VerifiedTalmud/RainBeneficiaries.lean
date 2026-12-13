import VerifiedTalmud.Catalog

namespace Talmud.RainBeneficiaries
open Catalog
set_option autoImplicit false

def breadth (p : Person) (r w : Nat) := p=«rabbi-abahu» ∧ r<r+w

theorem strict (r w : Nat) : breadth «rabbi-abahu» r w ↔ 0<w := by
  unfold breadth at *
  grind

theorem shared (r w k : Nat) : breadth «rabbi-abahu» (r+k) w ↔ breadth «rabbi-abahu» r w := by
  unfold breadth at *
  grind

end Talmud.RainBeneficiaries
