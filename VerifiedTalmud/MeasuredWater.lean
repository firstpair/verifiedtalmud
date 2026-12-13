import VerifiedTalmud.Catalog

namespace Talmud.MeasuredWater
open Catalog

/- SOURCE: Chullin 25b:11.
MODELING: Judah’s tithe dispute concerns temed of unchanged volume. Compare measured input with the amount recovered, allowing equal countervailing additions and losses. -/

def measuredWater (p : Person) (poured : Nat) (added : Nat) (lost : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (poured+added=lost+poured)

theorem criterion (poured : Nat) (added : Nat) (lost : Nat) : measuredWater «rabbi-yehudah-b-ilai» poured added lost ↔ added=lost := by
  unfold measuredWater at *
  grind

theorem consequence (poured : Nat) (added : Nat) (lost : Nat) (k : Nat) : measuredWater «rabbi-yehudah-b-ilai» poured (added+k) (lost+k) ↔ measuredWater «rabbi-yehudah-b-ilai» poured added lost := by
  unfold measuredWater at *
  grind

end Talmud.MeasuredWater
