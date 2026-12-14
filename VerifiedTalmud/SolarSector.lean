import VerifiedTalmud.Catalog

namespace Talmud.SolarSector
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:1:14.
MODELING: Unwrap the horizon so the sunrise and sunset arcs are nonoverlapping and in that order. The text assigns the remainder to north and south, collectively here. -/

def east (low : Nat) (high : Nat) (direction : Nat) := low≤direction ∧ direction≤high

def west (westLow : Nat) (westHigh : Nat) (direction : Nat) := westLow≤direction ∧ direction≤westHigh

theorem uniqueness (low : Nat) (high : Nat) (westLow : Nat) (westHigh : Nat) (direction : Nat) : high<westLow → ¬(east low high direction ∧ west westLow westHigh direction) := by
  unfold east west at *
  grind

theorem complement (low : Nat) (high : Nat) (westLow : Nat) (westHigh : Nat) (direction : Nat) : low≤high → high<westLow → westLow≤westHigh → (¬east low high direction ∧ ¬west westLow westHigh direction ↔ direction<low ∨ high<direction ∧ direction<westLow ∨ westHigh<direction) := by
  unfold east west at *
  grind

end Talmud.SolarSector
