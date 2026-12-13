import VerifiedTalmud.Catalog

namespace Talmud.AcquisitionOrResidence
open Catalog

/- SOURCE: Eruvin 49a:19–25.
MODELING: For the two suggested contrasts, model acquisition through a suitable utensil or food worth a peruta, and residence through food. The separate decree about coins is excluded. -/

def acquisition (p : Person) (utensil : Prop) (food : Prop) (worth : Prop) := p=«shmuel-(amora)» ∧ (utensil ∨ (food ∧ worth))

def residence (p : Person) (food : Prop) := p=«rabbah-b-nachmani» ∧ food

theorem opposingWitnesses (worth : Prop) : acquisition «shmuel-(amora)» True False worth ∧ ¬residence «rabbah-b-nachmani» False ∧ residence «rabbah-b-nachmani» True ∧ ¬acquisition «shmuel-(amora)» False True False := by
  unfold acquisition residence at *
  grind

theorem commonFoodCase (utensil : Prop) (food : Prop) (worth : Prop) : ¬utensil → (¬(acquisition «shmuel-(amora)» utensil food worth ↔ residence «rabbah-b-nachmani» food) ↔ food ∧ ¬worth) := by
  unfold acquisition residence at *
  grind

end Talmud.AcquisitionOrResidence
