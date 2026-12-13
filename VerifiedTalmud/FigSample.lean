import VerifiedTalmud.Catalog

namespace Talmud.FigSample
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:2:2.
MODELING: Tanḥum bar Marion reports the test in Yohanan’s name. Treat within a full day inclusively in integer hours and require ripening no earlier than sampling. -/

def obliged (p : Person) (picked : Nat) (ripe : Nat) := p=«rebbi-tanhum-b-marion» ∧ picked≤ripe ∧ ripe≤picked+24

theorem criticalHour (picked : Nat) (ripe : Nat) : obliged «rebbi-tanhum-b-marion» picked ripe ∧ ¬obliged «rebbi-tanhum-b-marion» picked (ripe+1) ↔ ripe=picked+24 := by
  unfold obliged at *
  grind

theorem shiftedClock (picked : Nat) (ripe : Nat) (delay : Nat) : obliged «rebbi-tanhum-b-marion» (picked+delay) (ripe+delay) ↔ obliged «rebbi-tanhum-b-marion» picked ripe := by
  unfold obliged at *
  grind

end Talmud.FigSample
