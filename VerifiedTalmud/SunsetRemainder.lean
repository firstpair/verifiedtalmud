import VerifiedTalmud.Catalog

namespace Talmud.SunsetRemainder
open Catalog

/- SOURCE: Niddah 33a:20–23.
MODELING: Use discrete time with a positive tick strictly between observation and sunset as countable remainder in the suggested answer to Rava. -/

def remaining (p : Person) (eventTime : Nat) (sunset : Nat) := p=«rami-b-hama» ∧ eventTime+1<sunset

theorem lastTick (eventTime : Nat) (sunset : Nat) : eventTime<sunset → (¬remaining «rami-b-hama» eventTime sunset ↔ eventTime+1=sunset) := by
  unfold remaining at *
  grind

theorem delayTolerance (eventTime : Nat) (sunset : Nat) : remaining «rami-b-hama» eventTime sunset → ∀ n : Nat, remaining «rami-b-hama» (eventTime+n) sunset ↔ n<sunset-(eventTime+1) := by
  unfold remaining at *
  grind

end Talmud.SunsetRemainder
