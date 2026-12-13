import VerifiedTalmud.Catalog

namespace Talmud.SuspendedKnowledge
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 1:2:1.
MODELING: Limit to prior awareness and intervening lapse. Distinguish present obligation from the suspension pending awareness. -/

def obligation (knew : Prop) (forgot : Prop) (recalls : Prop) := knew ∧ forgot ∧ recalls

def suspended (knew : Prop) (forgot : Prop) (recalls : Prop) := knew ∧ forgot ∧ ¬recalls

theorem exhaustion (knew : Prop) (forgot : Prop) (recalls : Prop) : knew ∧ forgot ↔ (obligation knew forgot recalls ∨ suspended knew forgot recalls) ∧ ¬(obligation knew forgot recalls ∧ suspended knew forgot recalls) := by
  unfold obligation suspended at *
  grind

theorem restoration (knew : Prop) (forgot : Prop) (recalls : Prop) : suspended knew forgot recalls → obligation knew forgot True ∧ ¬suspended knew forgot True := by
  unfold obligation suspended at *
  grind

end Talmud.SuspendedKnowledge
