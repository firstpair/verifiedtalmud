import VerifiedTalmud.Catalog

namespace Talmud.DifferentWinePeriods
open Catalog

/- SOURCE: Sanhedrin 70a:8–11.
MODELING: For the two textual tests use completed days from pressing and half-open intervals of three and forty days. The first marks the initial fermentation category, the second the longer separate exclusion. -/

def early (elapsed : Nat) := elapsed<3

def longer (elapsed : Nat) := elapsed<40

theorem disagreementInterval (elapsed : Nat) : longer elapsed ∧ ¬early elapsed ↔ 3≤elapsed ∧ elapsed<40 := by
  unfold early longer at *
  grind

theorem offsetOfBoundaries (elapsed : Nat) : longer (elapsed+37) ↔ early elapsed := by
  unfold early longer at *
  grind

end Talmud.DifferentWinePeriods
