import VerifiedTalmud.Catalog

namespace Talmud.ShiloSeatingOrder
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:2:11.
MODELING: Model the final negotiation in a three-position ordering. Respect Samuel's preference for Rav, the family's insistence on second and distinct seats. -/

def honour (p : Person) (ravSlot : Nat) (samuelSlot : Nat) := p=«shmuel-(amora)» ∧ ravSlot<samuelSlot

def seating (ravSlot : Nat) (houseSlot : Nat) (samuelSlot : Nat) := houseSlot=2 ∧ 1≤ravSlot ∧ samuelSlot≤3 ∧ ravSlot≠houseSlot ∧ samuelSlot≠houseSlot

theorem forcedConcession (ravSlot : Nat) (houseSlot : Nat) (samuelSlot : Nat) : seating ravSlot houseSlot samuelSlot → (honour «shmuel-(amora)» ravSlot samuelSlot ↔ ravSlot=1 ∧ samuelSlot=3) := by
  unfold honour seating at *
  grind

theorem relaxingTheFamilyClaim (ravSlot : Nat) (houseSlot : Nat) (samuelSlot : Nat) : honour «shmuel-(amora)» ravSlot samuelSlot → 1≤ravSlot → samuelSlot=2 → 1≤houseSlot → houseSlot≤3 → houseSlot≠ravSlot → houseSlot≠samuelSlot → houseSlot=3 := by
  unfold honour at *
  grind

end Talmud.ShiloSeatingOrder
