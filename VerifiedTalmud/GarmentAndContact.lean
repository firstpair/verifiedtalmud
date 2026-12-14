import VerifiedTalmud.Catalog

namespace Talmud.GarmentAndContact
open Catalog

/- SOURCE: Eruvin 103b:9–12.
MODELING: Small sash in the first version. Under Yohanan's location test combine garment placement with a separate interposition concern restricted to active contact of the right hand. -/

def clearance (p : Person) (clothed : Prop) (rightHand : Prop) (active : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬clothed ∧ ¬(rightHand ∧ active)

theorem independentObjection (clothed : Prop) (rightHand : Prop) (active : Prop) : ¬clothed → (¬clearance «rabbi-yochanan-b-napacha» clothed rightHand active ↔ rightHand ∧ active) := by
  unfold clearance at *
  grind

theorem twoAnswers (clothed : Prop) (rightHand : Prop) (active : Prop) : clearance «rabbi-yochanan-b-napacha» clothed rightHand active ↔ ¬clothed ∧ (¬rightHand ∨ rightHand ∧ ¬active) := by
  unfold clearance at *
  grind

end Talmud.GarmentAndContact
