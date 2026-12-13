import VerifiedTalmud.Catalog

namespace Talmud.GrowthAtGround
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:2:4.
MODELING: Rav's reported classification places growth below three handbreadths at ground level. Use a positive subdivision of a handbreadth. -/

def ground (p : Person) (height : Nat) (unit : Nat) := p=rav ∧ height<3*unit

theorem crossingTest (height : Nat) (unit : Nat) (rise : Nat) : ground rav height unit → (¬ground rav (height+rise) unit ↔ 3*unit-height≤rise) := by
  unfold ground at *
  grind

theorem finalUnit (height : Nat) (unit : Nat) : 0<unit → (ground rav height unit ∧ ¬ground rav (height+1) unit ↔ height=3*unit-1) := by
  unfold ground at *
  grind

end Talmud.GrowthAtGround
