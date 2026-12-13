import VerifiedTalmud.Catalog

namespace Talmud.EldersGiftWindow
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:8:10.
MODELING: Test gifts strictly inside the reported early-year interval versus after the great fast, leaving the boundary days open. -/

def accept (newYear : Nat) (fast : Nat) (first : Nat) := newYear<first ∧ first<fast

def decline (fast : Nat) (second : Nat) := fast<second

theorem orderingConstraint (newYear : Nat) (fast : Nat) (first : Nat) (second : Nat) : accept newYear fast first → decline fast second → first+2≤second ∧ newYear<second := by
  unfold accept decline at *
  grind

theorem narrowestSpan (newYear : Nat) (fast : Nat) (first : Nat) (second : Nat) : accept newYear fast first → decline fast second → second=first+2 → fast=first+1 ∧ second=fast+1 := by
  unfold accept decline at *
  grind

end Talmud.EldersGiftWindow
