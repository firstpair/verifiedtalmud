import VerifiedTalmud.Catalog

namespace Talmud.RedemptionIntervention
open Catalog
set_option autoImplicit false

def adjacent (p : Person) (s r : Nat) := p=«shimon-bar-yochai» ∧ (r=s+1)

theorem interruption (s r d : Nat) (x : s<d) (k : d<r) : ¬adjacent «shimon-bar-yochai» s r ∧ s+2≤r := by
  unfold adjacent at *
  grind

theorem shift (s r n : Nat) (h : adjacent «shimon-bar-yochai» s r) : adjacent «shimon-bar-yochai» (s+n) (r+n) ∧ (0<n → ¬adjacent «shimon-bar-yochai» s (r+n)) := by
  unfold adjacent at *
  grind

end Talmud.RedemptionIntervention
