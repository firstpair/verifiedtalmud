import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayIntervention
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:1:10.
MODELING: Test the described intervening event strictly within the thirty-day period in Rabbi Yudan's question. No inference on validity of the later act. -/

def interval (start : Nat) (intervening : Nat) (finish : Nat) := finish=start+30 ∧ start<intervening ∧ intervening<finish

theorem bothGaps (start : Nat) (intervening : Nat) (finish : Nat) : interval start intervening finish → 0<intervening-start ∧ 0<finish-intervening ∧ (intervening-start)+(finish-intervening)=30 := by
  unfold interval at *
  grind

theorem midpoint (start : Nat) (intervening : Nat) (finish : Nat) : interval start intervening finish → (intervening-start=finish-intervening ↔ intervening=start+15) := by
  unfold interval at *
  grind

end Talmud.ThirtyDayIntervention
