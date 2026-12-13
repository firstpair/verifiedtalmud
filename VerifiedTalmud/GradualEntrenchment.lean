import VerifiedTalmud.Catalog

namespace Talmud.GradualEntrenchment
open Catalog

/- SOURCE: Sukkah 52b:4–5.
MODELING: Rava's sequence describes successive stages in the parable. Use strictly ordered ticks without asserting durations. -/

def stages (p : Person) (traveler : Nat) (guest : Nat) (resident : Nat) := p=rava ∧ traveler<guest ∧ guest<resident

theorem intermediateStage (traveler : Nat) (guest : Nat) (resident : Nat) : stages rava traveler guest resident → traveler+2≤resident := by
  unfold stages at *
  grind

theorem unequalIntervals (traveler : Nat) (guest : Nat) (resident : Nat) : stages rava traveler guest resident → (resident-guest<guest-traveler ↔ traveler+resident<2*guest) := by
  unfold stages at *
  grind

end Talmud.GradualEntrenchment
