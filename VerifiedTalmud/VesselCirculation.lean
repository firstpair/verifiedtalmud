import VerifiedTalmud.Catalog

namespace Talmud.VesselCirculation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:6:1.
MODELING: The handing chain takes a full vessel and returns an empty one. Count completed exchanges plus any still pending, without resolving the separate terminology dispute among Mana and Hananiah. -/

def vesselCirculation (received : Nat) (returned : Nat) (pending : Nat) := received=returned+pending

theorem criterion (received : Nat) (returned : Nat) (pending : Nat) (h : vesselCirculation received returned pending) : received-returned=pending := by
  unfold vesselCirculation at *
  grind

theorem consequence (received : Nat) (returned : Nat) (pending : Nat) (h : vesselCirculation received returned pending) (p0 : 0<pending) : vesselCirculation received (returned+1) (pending-1) := by
  unfold vesselCirculation at *
  grind

end Talmud.VesselCirculation
