import VerifiedTalmud.Catalog

namespace Talmud.CourtyardMidpoint
open Catalog

/- SOURCE: Yoma 16a:2.
MODELING: Middot’s square courtyard. Measure distances along the eastern edge to the two named corners in whole cubits. -/

def span (south : Nat) (north : Nat) := south+north=135

theorem noMidpoint (south : Nat) (north : Nat) : span south north → south≠north := by
  unfold span at *
  grind

theorem nearestCorner (south : Nat) (north : Nat) : span south north → (south<north ↔ south≤67) := by
  unfold span at *
  grind

end Talmud.CourtyardMidpoint
