import VerifiedTalmud.Catalog

namespace Talmud.CountingNight
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 2:7:2.
MODELING: Use ordered ticks and the synchronized reading in Johanan’s attribution. Test exact nightfall against the entire night interval. -/

def window (p : Person) (dark : Nat) (dawn : Nat) (cut : Nat) (countDay : Nat) := p=«rabbi-yochanan-b-napacha» ∧ dark≤cut ∧ cut<dawn ∧ countDay=cut

def extra (dark : Nat) (countDay : Nat) := countDay>dark

theorem delayedStart (dark : Nat) (dawn : Nat) (cut : Nat) (countDay : Nat) : window «rabbi-yochanan-b-napacha» dark dawn cut countDay → extra dark countDay → dark+2≤dawn := by
  unfold window extra at *
  grind

theorem oneTickDelay (dark : Nat) (dawn : Nat) : window «rabbi-yochanan-b-napacha» dark dawn (dark+1) (dark+1) ↔ dark+2≤dawn := by
  unfold window at *
  grind

end Talmud.CountingNight
