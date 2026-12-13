import VerifiedTalmud.Catalog

namespace Talmud.HarvestReturn
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:2:1–2.
MODELING: Compare Hillel's school’s initial grain-only scope with the broader teaching it accepted. The harvest calendar explains why the example is common. Do not identify unqualified Mana. -/

def harvestReturn (grain : Prop) (olives : Prop) (abroad : Prop) := grain ∨ olives ∨ abroad

theorem criterion (grain : Prop) (olives : Prop) (abroad : Prop) : harvestReturn grain olives abroad ∧ ¬grain ↔ ¬grain ∧ (olives ∨ abroad) := by
  unfold harvestReturn at *
  grind

theorem consequence (grain : Prop) (olives : Prop) (h : grain ∨ olives) : harvestReturn grain olives True ↔ harvestReturn grain olives False := by
  unfold harvestReturn at *
  grind

/- SOURCE: Jerusalem Talmud Yevamot 15:2:2.
MODELING: Yose son of Abun’s seasonal interpretation has summer and winter meeting. Model their junction as a shared endpoint. Exclude the separate homiletical alternatives. -/

def seasonalJunction (p : Person) (summerEnd : Nat) (winterStart : Nat) (day : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (day=summerEnd ∧ day=winterStart)

theorem seasonalJunctionCase (summerEnd : Nat) (winterStart : Nat) : seasonalJunction «rebbi-yose-b-rebbu-abun» summerEnd winterStart summerEnd ↔ summerEnd=winterStart := by
  unfold seasonalJunction at *
  grind

theorem seasonalJunctionResult (summerEnd : Nat) (winterStart : Nat) (day : Nat) (otherDay : Nat) (h : seasonalJunction «rebbi-yose-b-rebbu-abun» summerEnd winterStart day) (k : seasonalJunction «rebbi-yose-b-rebbu-abun» summerEnd winterStart otherDay) : day=otherDay := by
  unfold seasonalJunction at *
  grind

end Talmud.HarvestReturn
