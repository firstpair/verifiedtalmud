import VerifiedTalmud.Catalog

namespace Talmud.PairedLotMaterials
open Catalog

/- SOURCE: Yoma 37a:12–14.
MODELING: For the two lots compare the rejected gold analogy with the stated requirements of equality. Assume material equality entails matching gold status. Other allowed materials can differ. -/

def pair (equalSize : Prop) (equalMaterial : Prop) := equalSize ∧ equalMaterial

def gold (equalSize : Prop) (firstGold : Prop) (secondGold : Prop) := equalSize ∧ firstGold ∧ secondGold

def sound (equalMaterial : Prop) (firstGold : Prop) (secondGold : Prop) := (equalMaterial → (firstGold ↔ secondGold)) ∧ (firstGold ∧ secondGold → equalMaterial)

theorem additionalMaterials (equalSize : Prop) (equalMaterial : Prop) (firstGold : Prop) (secondGold : Prop) : sound equalMaterial firstGold secondGold → (pair equalSize equalMaterial ∧ ¬gold equalSize firstGold secondGold ↔ equalSize ∧ equalMaterial ∧ ¬firstGold ∧ ¬secondGold) := by
  unfold pair gold sound at *
  grind

theorem noMixedMetals (equalSize : Prop) (equalMaterial : Prop) (firstGold : Prop) (secondGold : Prop) : sound equalMaterial firstGold secondGold → ¬(firstGold ↔ secondGold) → ¬pair equalSize equalMaterial ∧ ¬gold equalSize firstGold secondGold := by
  unfold pair gold sound at *
  grind

end Talmud.PairedLotMaterials
