import VerifiedTalmud.Catalog

namespace Talmud.RiderPrayerFallback
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:5:1.
MODELING: Compare the donkey rider's ranked alternatives with the instruction to a vessel passenger. Test the listed fallback, not the general need for intention. -/

def descend (canDismount : Prop) (vessel : Prop) := ¬vessel ∧ canDismount

def turn (canDismount : Prop) (canTurn : Prop) (vessel : Prop) := ¬vessel ∧ ¬canDismount ∧ canTurn

def focus (canDismount : Prop) (canTurn : Prop) (vessel : Prop) := vessel ∨ (¬canDismount ∧ ¬canTurn)

theorem exhaustivePriority (canDismount : Prop) (canTurn : Prop) (vessel : Prop) : focus canDismount canTurn vessel ↔ ¬descend canDismount vessel ∧ ¬turn canDismount canTurn vessel := by
  unfold descend turn focus at *
  grind

theorem whenTurningHelps (canDismount : Prop) (vessel : Prop) : ¬(focus canDismount True vessel ↔ focus canDismount False vessel) ↔ ¬vessel ∧ ¬canDismount := by
  unfold focus at *
  grind

end Talmud.RiderPrayerFallback
