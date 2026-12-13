import VerifiedTalmud.Catalog

namespace Talmud.BeamPosition
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 23:5:1.
MODELING: A broken beam may be supported against further sinking without raising it. Encode the two separate directional restrictions on final height. -/

def beamPosition (initial : Nat) (finalHeight : Nat) := ¬initial<finalHeight ∧ ¬finalHeight<initial

theorem criterion (initial : Nat) (finalHeight : Nat) : beamPosition initial finalHeight ↔ finalHeight=initial := by
  unfold beamPosition at *
  grind

theorem consequence (initial : Nat) (finalHeight : Nat) (next : Nat) (h : beamPosition initial finalHeight) (k : beamPosition finalHeight next) : beamPosition initial next := by
  unfold beamPosition at *
  grind

end Talmud.BeamPosition
