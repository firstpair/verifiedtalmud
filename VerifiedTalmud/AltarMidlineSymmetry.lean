import VerifiedTalmud.Catalog

namespace Talmud.AltarMidlineSymmetry
open Catalog

/- SOURCE: Zevachim 53a:9.
MODELING: Use coordinates in a common unit and the halfway separation. Points on the painted line itself are outside both open halves here. -/

def below (height : Nat) (low : Nat) := 2*low<height

def above (height : Nat) (high : Nat) := height<2*high

theorem mirrorProperty (height : Nat) (low : Nat) (high : Nat) : low+high=height → (below height low ↔ above height high) := by
  unfold below above at *
  grind

theorem balancedDisplacement (height : Nat) (low : Nat) (high : Nat) : below height low → above height high → (height-2*low=2*high-height ↔ low+high=height) := by
  unfold below above at *
  grind

end Talmud.AltarMidlineSymmetry
