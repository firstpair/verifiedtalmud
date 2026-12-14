import VerifiedTalmud.Catalog

namespace Talmud.SeasonedBird
open Catalog

/- SOURCE: Chullin 112a:5–6.
MODELING: Use the edible condiment case and read cracks and seasoning as qualifications to the roasted branch. Limit Samuel's salt analogy as in the explanation. -/

def mild (p : Person) (edible : Prop) := p=«shmuel-(amora)» ∧ edible

def peel (edible : Prop) (roasted : Prop) (cracks : Prop) (spiced : Prop) := edible ∧ roasted ∧ ¬cracks ∧ ¬spiced

def excluded (edible : Prop) (roasted : Prop) (cracks : Prop) (spiced : Prop) := edible ∧ roasted ∧ (cracks ∨ spiced)

theorem conditionalPartition (edible : Prop) (roasted : Prop) (cracks : Prop) (spiced : Prop) : mild «shmuel-(amora)» edible → ((peel edible roasted cracks spiced ∨ excluded edible roasted cracks spiced) ↔ roasted) := by
  unfold mild peel excluded at *
  grind

theorem effectOfSeasoning (edible : Prop) (roasted : Prop) (cracks : Prop) : peel edible roasted cracks False ∧ excluded edible roasted cracks True ↔ mild «shmuel-(amora)» edible ∧ roasted ∧ ¬cracks := by
  unfold mild peel excluded at *
  grind

end Talmud.SeasonedBird
