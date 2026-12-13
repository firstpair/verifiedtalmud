import VerifiedTalmud.Catalog

namespace Talmud.FourCubitFind
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:2:3.
MODELING: Lakish transmits a four-cubit acquisition rule. Model a closed interval measured in positive ticks and outward translation along a single ray. -/

def within (p : Person) (distance : Nat) (unit : Nat) := p=«rabbi-shimon-b-lakish» ∧ distance≤4*unit

theorem marginForDisplacement (distance : Nat) (unit : Nat) (shift : Nat) : within «rabbi-shimon-b-lakish» distance unit → (within «rabbi-shimon-b-lakish» (distance+shift) unit ↔ shift≤4*unit-distance) := by
  unfold within at *
  grind

theorem uniqueFinalTick (distance : Nat) (unit : Nat) : within «rabbi-shimon-b-lakish» distance unit ∧ ¬within «rabbi-shimon-b-lakish» (distance+1) unit ↔ distance=4*unit := by
  unfold within at *
  grind

end Talmud.FourCubitFind
