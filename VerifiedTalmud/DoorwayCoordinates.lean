import VerifiedTalmud.Catalog

namespace Talmud.DoorwayCoordinates
open Catalog

/- SOURCE: Menachot 33b:1–2.
MODELING: Combine upper third and public edge as independent vertical and horizontal bounds. Include the boundary and use common ticks. -/

def position (p : Person) (height : Nat) (topGap : Nat) (depth : Nat) (unit : Nat) := p=rava ∧ 3*topGap≤height ∧ depth≤unit

theorem allowableDisplacement (height : Nat) (topGap : Nat) (depth : Nat) (unit : Nat) : position rava height topGap depth unit → ∀ a b : Nat, (position rava height (topGap+a) (depth+b) unit ↔ 3*a≤height-3*topGap ∧ b≤unit-depth) := by
  unfold position at *
  grind

theorem cornerRigidity (height : Nat) (topGap : Nat) (depth : Nat) (unit : Nat) : height=3*topGap → depth=unit → ∀ a b : Nat, position rava height (topGap+a) (depth+b) unit → a=0 ∧ b=0 := by
  unfold position at *
  grind

end Talmud.DoorwayCoordinates
