import VerifiedTalmud.Catalog

namespace Talmud.ReaderFloors
open Catalog

/- SOURCE: Megillah 21a:13.
MODELING: Compare the festival, Atonement and Sabbath reader floors with additions permitted. Treat these as distinct calendar cases. -/

def festival (readers : Nat) := 5≤readers

def atonement (readers : Nat) := 6≤readers

def sabbath (readers : Nat) := 7≤readers

theorem intermediateSize (readers : Nat) : atonement readers ∧ ¬sabbath readers ↔ readers=6 := by
  unfold atonement sabbath at *
  grind

theorem smallestFestivalOnly (readers : Nat) : festival readers → ¬atonement readers → ¬sabbath (readers+1) ∧ sabbath (readers+2) := by
  unfold festival atonement sabbath at *
  grind

end Talmud.ReaderFloors
