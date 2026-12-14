import VerifiedTalmud.Catalog

namespace Talmud.WashedFleeceWeight
open Catalog

/- SOURCE: Chullin 138a:3.
MODELING: Use the priest's cleaning as a mass loss with five sela required afterward. -/

def batch (raw : Nat) (loss : Nat) (washed : Nat) := raw=washed+loss

def meets (washed : Nat) := 5≤washed

theorem allowanceForCleaning (raw : Nat) (loss : Nat) (washed : Nat) : batch raw loss washed → (meets washed ↔ 5+loss≤raw) := by
  unfold batch meets at *
  grind

theorem borderlineDelivery (raw : Nat) (loss : Nat) (washed : Nat) : batch raw loss washed → raw=5 → (meets washed ↔ loss=0) := by
  unfold batch meets at *
  grind

end Talmud.WashedFleeceWeight
