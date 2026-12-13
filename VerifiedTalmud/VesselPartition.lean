import VerifiedTalmud.Catalog

namespace Talmud.VesselPartition
open Catalog

/- SOURCE: Eruvin 90b:1.
MODELING: Use forward displacement within the ship. This is Samuel’s four-cubit test for walls made to exclude water. -/

def allowed (p : Person) (start : Nat) (stop : Nat) := p=«shmuel-(amora)» ∧ start≤stop ∧ stop≤start+4

theorem rangeRemainder (start : Nat) (stop : Nat) (extra : Nat) : allowed «shmuel-(amora)» start stop → (¬allowed «shmuel-(amora)» start (stop+extra) ↔ 4<(stop-start)+extra) := by
  unfold allowed at *
  grind

theorem splitMovement (start : Nat) (stop : Nat) (extra : Nat) : allowed «shmuel-(amora)» start stop → start≤extra → extra≤stop → allowed «shmuel-(amora)» extra stop := by
  unfold allowed at *
  grind

end Talmud.VesselPartition
