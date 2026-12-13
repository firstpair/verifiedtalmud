import VerifiedTalmud.Catalog

namespace Talmud.FestivalBlessingCounts
open Catalog

/- SOURCE: Sukkah 46a:1.
MODELING: Use only the quoted baraita for a continuous run starting on day one, with one use per day. Exclude preparation blessings and the later reconciliation. -/

def counts (days : Nat) (lulav : Nat) (sukkah : Nat) := 1≤days ∧ days≤7 ∧ lulav=days ∧ sukkah=1

theorem repetitionSurplus (days : Nat) (lulav : Nat) (sukkah : Nat) : counts days lulav sukkah → lulav-sukkah=days-1 ∧ lulav-sukkah≤6 := by
  unfold counts at *
  grind

theorem recoveringTheDay (days : Nat) (lulav : Nat) (sukkah : Nat) : counts days lulav sukkah → (lulav-sukkah=6 ↔ days=7) ∧ (lulav=sukkah ↔ days=1) := by
  unfold counts at *
  grind

end Talmud.FestivalBlessingCounts
