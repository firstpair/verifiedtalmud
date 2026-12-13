import VerifiedTalmud.Catalog

namespace Talmud.TiltReach
open Catalog
set_option autoImplicit false

def reach (p : Person) (h k : Nat) := p=«rabbi-yirmeyah» ∧ h-k<10

theorem minimal (h k : Nat) : reach «rabbi-yirmeyah» h k ↔ h-9≤k := by
  unfold reach at *
  grind

theorem raise (h k r : Nat) (x : reach «rabbi-yirmeyah» h k) : reach «rabbi-yirmeyah» (h+r) k ↔ r≤k+9-h := by
  unfold reach at *
  grind

end Talmud.TiltReach
