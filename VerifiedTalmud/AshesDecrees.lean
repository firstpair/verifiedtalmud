import VerifiedTalmud.Catalog

namespace Talmud.AshesDecrees
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 7:3:9.
MODELING: Abbahu’s account of the temporary imposition followed by withdrawal. Stages are ordered events, not historical dates. -/

def active (p : Person) (stage : Nat) (start : Nat) (stop : Nat) := p=«rabbi-abahu» ∧ start≤stage ∧ stage<stop

theorem entryEvent (stage : Nat) (start : Nat) (stop : Nat) : ¬active «rabbi-abahu» stage start stop ∧ active «rabbi-abahu» (stage+1) start stop ↔ stage+1=start ∧ start<stop := by
  unfold active at *
  grind

theorem exitEvent (stage : Nat) (start : Nat) (stop : Nat) : active «rabbi-abahu» stage start stop ∧ ¬active «rabbi-abahu» (stage+1) start stop ↔ stage+1=stop ∧ start<stop := by
  unfold active at *
  grind

end Talmud.AshesDecrees
