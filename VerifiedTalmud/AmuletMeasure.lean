import VerifiedTalmud.Catalog

namespace Talmud.AmuletMeasure
open Catalog

/- SOURCE: Shabbat 79a:3.
MODELING: Nahman uses the same amulet measure for the three quantities. Treat each action separately and compare simultaneous numerical sufficiency. -/

def sized (p : Person) (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) := p=«rav-nachman-b-yaakov» ∧ unitSize≤carried ∧ unitSize≤tanned ∧ unitSize≤intended

theorem smallestQuantity (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) : tanned≤carried → tanned≤intended → (sized «rav-nachman-b-yaakov» carried tanned intended unitSize ↔ unitSize≤tanned) := by
  unfold sized at *
  grind

theorem tightThreshold (carried : Nat) (tanned : Nat) (intended : Nat) (unitSize : Nat) : sized «rav-nachman-b-yaakov» carried tanned intended unitSize → (¬sized «rav-nachman-b-yaakov» carried tanned intended (unitSize+1) ↔ carried=unitSize ∨ tanned=unitSize ∨ intended=unitSize) := by
  unfold sized at *
  grind

end Talmud.AmuletMeasure
